module

public import leanSphincs.Scheme.Keccak

@[expose] public section

/-!
# A digest as 32 bytes, and a block of the sponge's output

The proofs' random oracle answers Keccak-256 as `32` bytes (`Transfer.DigestBytes`); the statement's
digest is four 64-bit words (`Keccak.Digest256`), whose bytes `Digest256.toBytes` lists, the
statement's `digestBytes` as a vector.
-/

namespace leanSphincs.Transfer

/-- A 32-byte Keccak-256 digest. -/
abbrev DigestBytes := Vector UInt8 32

/-- The rate of a Keccak state, its first 136 bytes: a block of SHAKE256's output, and the block
whose first 32 bytes are a Keccak-256 digest. -/
abbrev RateBytes := Vector UInt8 136

/-- The 104 bytes of a block after the Keccak-256 digest. -/
abbrev ExtBytes := Vector UInt8 104

end leanSphincs.Transfer

namespace leanSphincs.Keccak

/-- The 32 bytes of a digest as a vector (`Transfer.DigestBytes`). -/
def Digest256.toBytes (digest : Digest256) : Vector UInt8 32 :=
  ⟨(digestBytes digest).toArray, by
    obtain ⟨⟨l⟩, hl⟩ := digest
    match l, hl with
    | [_, _, _, _], _ => rfl⟩

end leanSphincs.Keccak

end
