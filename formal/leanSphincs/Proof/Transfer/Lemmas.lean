module

public import leanSphincs.Proof.Transfer.Prob
public import leanSphincs.Proof.Transfer.Sponge
public import leanSphincs.Proof.Transfer.Defs

@[expose] public section

/-!
# The permutation calls of a hash

A hash of `n` bytes, Keccak-256 or SHAKE256, pads to `⌊n / 136⌋ + 1` blocks (`dualPad_length`), one
permutation call each (leanVM's `keccakPad_length`, for the two functions' padding).
-/

namespace Common

/-- Splitting a list whose length is a multiple of 136 gives a block per 136 bytes. -/
theorem toBlocks_length (bs : List UInt8) (h : bs.length % 136 = 0) :
    (toBlocks bs).length = bs.length / 136 := by
  induction bs using toBlocks.induct with
  | case1 => simp [toBlocks]
  | case2 b bs ih =>
    rw [toBlocks, List.length_cons, ih (by simp only [List.length_drop]; omega)]
    simp only [List.length_drop, List.length_cons] at h ⊢
    have : 0 < bs.length + 1 := by omega
    omega

/-- **A hash of `n` bytes calls the permutation `⌊n / 136⌋ + 1` times**, Keccak-256 or
SHAKE256. -/
theorem dualPad_length (m : HashInput) :
    (dualPadding.pad m).length = m.bytes.length / 136 + 1 := by
  change (toBlocks (padBytes m.first m.bytes)).length = _
  rw [toBlocks_length _ (by rw [padBytes_length]; omega), padBytes_length]
  omega

end Common
