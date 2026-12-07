module

public import leanSphincs.Model.Keccak

/-!
# SHAKE256, read to 126 bytes

SHAKE256 (FIPS 202) over any permutation of the Keccak state, in any monad (`shake256With`), the
deployed one over Keccak-f[1600] (`shake256`): the sponge of Keccak-256 (`Model/Keccak.lean`:
rate `136` bytes, capacity `512` bits, the all-zero initial state) with SHAKE's padding, the message
followed by `0x1F ‖ 0^* ‖ 0x80` (one byte `0x9F` when `135` bytes remain in the last block), and the
first `126` bytes of the state after the last block as the output. `126 ≤ 136`: the output is read
from one state, with no further call of the permutation.

This file is not leanVM's: leanSPHINCS derives its signer's secrets with
`SHAKE256(P ‖ ADRS ‖ SK.seed)` read to `126` bytes (seven secrets of 18 bytes), and hashes everything else with
Keccak-256.
-/

@[expose] public section

namespace LeanVM.Protocol

open LeanVM.Parameters LeanVM.Semantics

namespace KeccakHash

/-- SHAKE256's first padding byte: the suffix bits `1111` of the extendable-output functions and the
first bit of the padding `pad10*1` (FIPS 202, Section 6.2 and B.2). -/
def shakePadFirst : UInt8 := 0x1F

/-- A SHAKE256 output of `126` bytes. -/
abbrev ShakeOutput := Vector UInt8 126

/-- The first `126` bytes of a state: byte `8i + k` is byte `k` of lane `i`, little-endian. -/
def squeeze126 (state : KeccakState) : ShakeOutput :=
  Vector.ofFn fun j : Fin 126 ↦ (wordBytes (Keccak.lane state (j.val / 8))).getD (j.val % 8) 0

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **SHAKE256 over a permutation `π`, read to 126 bytes**: absorb the message with SHAKE's
padding, and read the first `126` bytes of the state. -/
def shake256With (data : List UInt8) : m ShakeOutput := do
  let state ← absorbWith π shakePadFirst (data.length / rate) (Vector.replicate 25 0) data
  pure (squeeze126 state)

end With

/-- SHAKE256 read to 126 bytes, over Keccak-f[1600]. -/
def shake256 (data : List UInt8) : ShakeOutput :=
  Id.run (shake256With (fun s ↦ pure (keccakF1600 s)) data)

end KeccakHash

end LeanVM.Protocol
