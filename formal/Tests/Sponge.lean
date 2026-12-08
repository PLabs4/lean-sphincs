import Tests.Vectors
import leanSphincs.Proof.Transfer.Lanes

/-!
# Known answers of the proofs' sponge

The transfer is proved for the sponge on bytes of `Proof/Transfer/Sponge.lean` (`leanSphincs.Transfer.xofHashWith`:
the abstract sponge, the padding of the two functions on tagged inputs, the squeezing phase as zero
blocks, the rate of each state read), which `Proof/Transfer/Lanes.lean` proves equal to the
statement's functions on lanes (`xofHashLanes_rpm`, `keccak256With_eq_xof`, `shake256With_eq_xof`).
Here it is evaluated (`#guard`), over Keccak-f[1600] read on bytes, against the known answers of
`Tests/Vectors.lean`: Keccak-256 is the first 32 bytes of the block on a Keccak-256 input (`.inl`),
SHAKE256 read to `i + 1` blocks the blocks on a SHAKE256 input (`.inr (msg, i)`). The padding's
decoder is checked on the same inputs, with the zero blocks of the squeezing phase.
-/

namespace Tests

open leanSphincs.Lanes leanSphincs.Keccak leanSphincs.Model leanSphincs.Transfer

/-- Keccak-f[1600] on the bytes of the state. -/
def keccakFBytes (x : KState) : Id KState :=
  leanSphincs.Lanes.KState.toRpm (keccakF1600 (leanSphincs.Lanes.KState.ofRpm x))

/-- The proofs' sponge over Keccak-f[1600]: the blocks it reads. -/
def xofHash (msg : XofInput) : List RateBytes := Id.run (xofHashWith keccakFBytes msg)

/-- The bytes of the blocks. -/
def xofBytes (msg : XofInput) : List UInt8 := (xofHash msg).flatMap Vector.toList

/-- The Keccak-256 digest of the proofs' sponge: the first 32 bytes of its one block. -/
def keccakOf (msg : List UInt8) : List UInt8 := (xofBytes (.inl msg)).take 32

/-! ## Keccak-256: the first 32 bytes on `.inl` -/

#guard keccakOf [] = hex "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"

#guard keccakOf [0x61, 0x62, 0x63] =
  hex "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"

#guard keccakRamps.all fun v ↦ keccakOf (ramp v.1) = v.2

#guard [0, 3, 135, 136, 300].all fun n ↦ (xofHash (.inl (ramp n))).length = 1

/-! ## SHAKE256: the blocks on `.inr` -/

#guard (xofBytes (.inr ([], 0))).take 126 = shake126Empty

#guard (xofBytes (.inr ([0x61, 0x62, 0x63], 0))).take 126 = shake126Abc

#guard shake126Ramps.all fun v ↦ (xofBytes (.inr (ramp v.1, 0))).take 126 = v.2

-- Past the first block: `⌊(L - 1) / 136⌋ + 1` blocks for a read of `L` bytes.
#guard shakeLongRamps.all fun v ↦
  (xofHash (.inr (ramp v.1, (v.2.1 - 1) / 136))).length = (v.2.1 - 1) / 136 + 1 ∧
    (xofBytes (.inr (ramp v.1, (v.2.1 - 1) / 136))).take v.2.1 = v.2.2

#guard shakeWindows648.all fun v ↦
  ((xofBytes (.inr (ramp 82, 4))).drop v.1).take v.2.length = v.2

#guard shakeWindows9216.all fun v ↦
  ((xofBytes (.inr (ramp 82, 67))).drop v.1).take v.2.length = v.2

/-! ## The two functions differ, and the padding's decoder tells them apart -/

#guard [0, 3, 80, 84, 135, 136, 137].all fun n ↦
  xofHash (.inl (ramp n)) ≠ xofHash (.inr (ramp n, 0))

#guard [0, 3, 84, 134, 135, 136, 137, 271, 272].all fun n ↦
  xofUnpad (xofPad (.inl (ramp n))) = some (.inl (ramp n)) ∧
    (xofPad (.inl (ramp n))).length = n / 136 + 1 ∧
      [0, 1, 4, 67].all fun i ↦
        xofUnpad (xofPad (.inr (ramp n, i))) = some (.inr (ramp n, i)) ∧
          xofPad (.inl (ramp n)) ≠ xofPad (.inr (ramp n, i)) ∧
            (xofPad (.inr (ramp n, i))).length = n / 136 + 1 + i

-- A zero block after a Keccak-256 input, and a block list that is no padding, decode to nothing.
#guard xofUnpad (xofPad (.inl (ramp 3)) ++ [zeroBlock]) = none

#guard xofUnpad [zeroBlock] = none

end Tests
