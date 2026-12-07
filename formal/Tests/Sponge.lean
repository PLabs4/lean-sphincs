import Tests.Vectors
import leanSphincs.Proof.Transfer.Lanes

/-!
# Known answers of the proofs' sponge

The transfer is proved for the sponge on bytes of `Proof/Transfer/Sponge.lean` (`Common.dualHashWith`: the
abstract sponge, the padding of the two functions on tagged inputs, the first 126 bytes of the final
state), which `Proof/Transfer/Lanes.lean` proves equal to the statement's functions on lanes
(`wideHashWith_rpm`, `keccak256With_eq_wide`, `shake256With_eq_wide`). Here it is evaluated
(`#guard`), over Keccak-f[1600] read on bytes, against the known answers of `Tests/Vectors.lean`:
Keccak-256 is the first 32 bytes on a Keccak-256 input (`.inl`), SHAKE256 the 126 bytes on a
SHAKE256 input (`.inr`). The padding's
decoder is checked on the same inputs.
-/

namespace Tests

open LeanVM LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash Common

/-- Keccak-f[1600] on the bytes of the state. -/
def keccakFBytes (x : KState) : Id KState :=
  LeanVM.KState.toRpm (keccakF1600 (LeanVM.Rpm.KState.ofRpm x))

/-- The proofs' sponge over Keccak-f[1600]. -/
def dualHash (msg : HashInput) : WideBytes := Id.run (dualHashWith keccakFBytes msg)

/-! ## Keccak-256: the first 32 bytes on `.inl` -/

#guard (dualHash (.inl [])).digest.toList =
  hex "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"

#guard (dualHash (.inl [0x61, 0x62, 0x63])).digest.toList =
  hex "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"

#guard keccakRamps.all fun v ↦ (dualHash (.inl (ramp v.1))).digest.toList = v.2

/-! ## SHAKE256 read to 126 bytes: the output on `.inr` -/

#guard (dualHash (.inr [])).toList = shake126Empty

#guard (dualHash (.inr [0x61, 0x62, 0x63])).toList = shake126Abc

#guard shake126Ramps.all fun v ↦ (dualHash (.inr (ramp v.1))).toList = v.2

/-! ## The two functions differ, and the padding's decoder tells them apart -/

#guard [0, 3, 80, 84, 135, 136, 137].all fun n ↦ dualHash (.inl (ramp n)) ≠ dualHash (.inr (ramp n))

#guard [0, 3, 84, 134, 135, 136, 137, 271, 272].all fun n ↦
  dualUnpad (dualPad (.inl (ramp n))) = some (.inl (ramp n)) ∧
    dualUnpad (dualPad (.inr (ramp n))) = some (.inr (ramp n)) ∧
      dualPad (.inl (ramp n)) ≠ dualPad (.inr (ramp n)) ∧
        (dualPad (.inl (ramp n))).length = n / 136 + 1 ∧
          (dualPad (.inr (ramp n))).length = n / 136 + 1

end Tests
