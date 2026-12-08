module

public import Scheme.Keccak

@[expose] public section

/-!
# A digest as 32 bytes, and a block of the sponge's output

`Keccak.Digest256` is four 64-bit words; `Digest256.toBytes` gives its 32 bytes.
-/

namespace leanSphincs.Transfer

/-- A 32-byte Keccak-256 digest. -/
abbrev DigestBytes := Vector UInt8 32

/-- The rate of a Keccak state, its first 136 bytes: a block of the sponge's output. -/
abbrev RateBytes := Vector UInt8 136

/-- The 104 bytes of a block after the Keccak-256 digest. -/
abbrev ExtBytes := Vector UInt8 104

end leanSphincs.Transfer

namespace leanSphincs.Keccak

/-- The 32 bytes of a digest. -/
def Digest256.toBytes (digest : Digest256) : Vector UInt8 32 :=
  ⟨(digestBytes digest).toArray, by
    obtain ⟨⟨l⟩, hl⟩ := digest
    match l, hl with
    | [_, _, _, _], _ => rfl⟩

end leanSphincs.Keccak

end
