module

public import leanSphincs.Model.Keccak

@[expose] public section

/-!
# A digest as 32 bytes, and the sponge's 126-byte output

The proofs' random oracle answers Keccak-256 as `32` bytes (`Common.DigestBytes`); the statement's
digest is four 64-bit words (`LeanVM.Protocol.Digest256`), whose bytes `Digest256.toBytes` lists, the
statement's `digestBytes` as a vector.

Changed from leanVM's `formal/common/Common/DigestBytes.lean`: `WideBytes` and `ExtBytes` are added,
the 126 bytes the proofs' sponge outputs here and the 94 of them after a Keccak-256 digest.
-/

namespace Common

/-- A 32-byte Keccak-256 digest. -/
abbrev DigestBytes := Vector UInt8 32

/-- The first 126 bytes of a Keccak state: the part of the rate the proofs' sponge outputs, a
SHAKE256 output read to 126 bytes, whose first 32 bytes are a Keccak-256 digest (not leanVM's). -/
abbrev WideBytes := Vector UInt8 126

/-- The 94 bytes of the wide output after the Keccak-256 digest (not leanVM's). -/
abbrev ExtBytes := Vector UInt8 94

end Common

namespace LeanVM.Protocol

/-- The 32 bytes of a digest as a vector (`Common.DigestBytes`). -/
def Digest256.toBytes (digest : Digest256) : Vector UInt8 32 :=
  ⟨(KeccakHash.digestBytes digest).toArray, by
    obtain ⟨⟨l⟩, hl⟩ := digest
    match l, hl with
    | [_, _, _, _], _ => rfl⟩

end LeanVM.Protocol

end
