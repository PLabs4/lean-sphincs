module

public import leanSphincs.Scheme.Keccak

/-!
# SHAKE256, read to any length

SHAKE256 (FIPS 202) over any permutation of the Keccak state, in any monad (`shake256With`), the
deployed one over Keccak-f[1600] (`shake256`): the sponge of Keccak-256 (`Scheme/Keccak.lean`:
rate `136` bytes, capacity `512` bits, the all-zero initial state) with SHAKE's padding, the message
followed by `0x1F ‖ 0^* ‖ 0x80` (one byte `0x9F` when `135` bytes remain in the last block), and an
output of any length: the first `136` bytes of the state after the last block of the message, then,
while more bytes are read, the permutation applied and the first `136` bytes of the new state
(`squeezeWith`). A call that reads `L ≥ 1` bytes of an `n`-byte message applies the permutation
`⌊n / 136⌋ + 1 + ⌊(L - 1) / 136⌋` times.

leanSPHINCS derives its signer's secrets with
`SHAKE256(P ‖ ADRS ‖ SK.seed)`, one call per WOTS+C key (read to 648 bytes) and per FORS tree (read
to 9,216 bytes), and hashes everything else with Keccak-256.
-/

@[expose] public section

namespace leanSphincs.Keccak

open Model

/-- SHAKE256's first padding byte: the suffix bits `1111` of the extendable-output functions and the
first bit of the padding `pad10*1` (FIPS 202, Section 6.2 and B.2). -/
def shakePadFirst : UInt8 := 0x1F

/-- The rate of a state, its first `136` bytes: byte `8i + k` is byte `k` of lane `i`,
little-endian. -/
def rateBytes (state : KeccakState) : Vector UInt8 136 :=
  Vector.ofFn fun j : Fin 136 ↦ (wordBytes (Keccak.lane state (j.val / 8))).getD (j.val % 8) 0

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The squeezing phase**: the rate of the state, then `more` times the permutation and the rate
of the new state: `more + 1` blocks of `136` bytes, `more` calls of `π`. -/
def squeezeWith : (more : ℕ) → KeccakState → m (List (Vector UInt8 136))
  | 0, state => pure [rateBytes state]
  | more + 1, state => do
    let next ← π state
    let rest ← squeezeWith more next
    pure (rateBytes state :: rest)

/-- **SHAKE256 over a permutation `π`, read to `outputBytes` bytes**: absorb the message with
SHAKE's padding, then squeeze the blocks that the output covers, `⌊(outputBytes - 1) / 136⌋ + 1`,
and read their first `outputBytes` bytes. -/
def shake256With (data : List UInt8) (outputBytes : ℕ) : m (Vector UInt8 outputBytes) := do
  let state ← absorbWith π shakePadFirst (data.length / rate) (Vector.replicate 25 0) data
  let blocks ← squeezeWith π ((outputBytes - 1) / rate) state
  pure (Vector.ofFn fun j : Fin outputBytes ↦ (blocks.flatMap Vector.toList).getD j.val 0)

end With

/-- SHAKE256 read to `outputBytes` bytes, over Keccak-f[1600]. -/
def shake256 (data : List UInt8) (outputBytes : ℕ) : Vector UInt8 outputBytes :=
  Id.run (shake256With (fun s ↦ pure (keccakF1600 s)) data outputBytes)

end leanSphincs.Keccak
