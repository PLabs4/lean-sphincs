module

public import leanSphincs.Scheme.Definitions

@[expose] public section

/-!
# Forgeries and signing transcripts

A forgery (a message and a signature), the signing oracle (a message, answered by a signature or
`none`) and the two conditions on its transcript that make a verifying forgery a win: at most
`signatureLimit` requests (`SigningTranscript.Valid`), and no answer that is the forgery
(`SigningTranscript.Contains`: strong unforgeability).
-/

open OracleComp OracleSpec

namespace leanSphincs

variable [Params]

/-- A forgery: a message and a signature. -/
structure Forgery where
  message : Message
  signature : Signature
deriving DecidableEq

/-- The signing oracle: a message, answered by a signature or `none` (the signer failed). -/
abbrev SigningSpec := Message →ₒ Option Signature

namespace SigningTranscript

/-- The adversary asked for at most `signatureLimit` signatures. -/
def Valid (log : QueryLog SigningSpec) : Prop := log.length ≤ signatureLimit

instance (log : QueryLog SigningSpec) : Decidable (Valid log) :=
  inferInstanceAs (Decidable (log.length ≤ signatureLimit))

/-- The transcript holds the forgery: its message, answered with its signature (strong
unforgeability: a new signature of a signed message is a forgery). -/
def Contains (log : QueryLog SigningSpec) (forgery : Forgery) : Prop :=
  ∃ entry ∈ log, entry.1 = forgery.message ∧ entry.2 = some forgery.signature

instance (log : QueryLog SigningSpec) (forgery : Forgery) : Decidable (Contains log forgery) :=
  inferInstanceAs
    (Decidable (∃ entry ∈ log, entry.1 = forgery.message ∧ entry.2 = some forgery.signature))

end SigningTranscript

end leanSphincs
