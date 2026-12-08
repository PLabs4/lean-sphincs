import leanSphincs

/-!
A check, not an assumption: this file adds no axiom and no declaration, only anonymous `example`s. It fails
to build if a headline theorem (`Statements/`), a definition of the model it is stated with (`Model/`) or a
parameter of one of the two keys is not the one written here: Lean compares each with the text below.
`#check` and `#print` do not show instance arguments (the key): the `example`s write the key at every place.
-/

/-! ## The five headline theorems -/

/--
info: leanSphincs.standardUsers : leanSphincs.Model.StronglyUnforgeable leanSphincs.Rpm.rpmScheme leanSphincs.signatureLimit
  (2 ^ 54) 143
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.standardUsers

/--
info: leanSphincs.automatedUsers : leanSphincs.Model.StronglyUnforgeable leanSphincs.Rpm.rpmScheme leanSphincs.signatureLimit
  (2 ^ 65) 143
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.automatedUsers

/--
info: leanSphincs.costsStandardUsers : leanSphincs.Rpm.Cost.keygenCost = 282639 ∧
  leanSphincs.Rpm.Cost.signCost = 17180334033 ∧ leanSphincs.Rpm.Cost.verifierCost = 1891
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.costsStandardUsers

/--
info: leanSphincs.costsAutomatedUsers : leanSphincs.Rpm.Cost.keygenCost = 2315255808 ∧
  leanSphincs.Rpm.Cost.signCost = 19495307215 ∧ leanSphincs.Rpm.Cost.verifierCost = 1891
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.costsAutomatedUsers

/--
info: @leanSphincs.correctness : ∀ [inst : leanSphincs.Params],
  leanSphincs.Model.Correct leanSphincs.Rpm.rpmScheme fun message response =>
    Option.map (fun signature => { message := message, signature := signature }) response
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.correctness

/-! The security of the two keys, the costs of the two keys and correctness, with the key written at every
place it is an argument; the security of the two keys once more with the signature limit as a number. -/

example :
    leanSphincs.Model.StronglyUnforgeable (@leanSphincs.Rpm.rpmScheme leanSphincs.standardUsersKey)
      (@leanSphincs.Params.signatureLimit leanSphincs.standardUsersKey) (2 ^ 54) 143 :=
  leanSphincs.standardUsers

example :
    leanSphincs.Model.StronglyUnforgeable (@leanSphincs.Rpm.rpmScheme leanSphincs.automatedUsersKey)
      (@leanSphincs.Params.signatureLimit leanSphincs.automatedUsersKey) (2 ^ 65) 143 :=
  leanSphincs.automatedUsers

example :
    leanSphincs.Model.StronglyUnforgeable (@leanSphincs.Rpm.rpmScheme leanSphincs.standardUsersKey)
      715800 (2 ^ 54) 143 :=
  leanSphincs.standardUsers

example :
    leanSphincs.Model.StronglyUnforgeable (@leanSphincs.Rpm.rpmScheme leanSphincs.automatedUsersKey)
      1480000000 (2 ^ 65) 143 :=
  leanSphincs.automatedUsers

example : @leanSphincs.Rpm.Cost.keygenCost leanSphincs.standardUsersKey = 282639 := leanSphincs.costsStandardUsers.1
example : @leanSphincs.Rpm.Cost.signCost leanSphincs.standardUsersKey = 17180334033 := leanSphincs.costsStandardUsers.2.1
example : @leanSphincs.Rpm.Cost.verifierCost leanSphincs.standardUsersKey = 1891 := leanSphincs.costsStandardUsers.2.2
example : @leanSphincs.Rpm.Cost.keygenCost leanSphincs.automatedUsersKey = 2315255808 := leanSphincs.costsAutomatedUsers.1
example : @leanSphincs.Rpm.Cost.signCost leanSphincs.automatedUsersKey = 19495307215 := leanSphincs.costsAutomatedUsers.2.1
example : @leanSphincs.Rpm.Cost.verifierCost leanSphincs.automatedUsersKey = 1891 := leanSphincs.costsAutomatedUsers.2.2

example (P : leanSphincs.Params) :
    leanSphincs.Model.Correct (@leanSphincs.Rpm.rpmScheme P)
      (fun (message : leanSphincs.Message) (response : Option (@leanSphincs.Signature P)) ↦
        response.map fun signature ↦ (⟨message, signature⟩ : @leanSphincs.Forgery P)) :=
  @leanSphincs.correctness P

/-! ## The scheme over the permutation

The scheme the theorems are about (`Scheme/OverPermutation.lean`): the algorithms of the key, each Keccak-256
query answered by Keccak-256 over `π` and each SHAKE256 query by SHAKE256 over `π` read to the length of the
call (`ShakeRead.bytes`: 50, 648, 9,216 or 234 bytes for the standard users' key). -/

/--
info: def leanSphincs.Rpm.rpmScheme : [inst : leanSphincs.Params] →
  leanSphincs.Model.SignatureScheme leanSphincs.MasterSeed leanSphincs.PublicKey leanSphincs.Seeded.SecretKey
    leanSphincs.Message (Option leanSphincs.Signature) leanSphincs.Forgery :=
fun [leanSphincs.Params] =>
  leanSphincs.Transfer.SchemeWithTwoHashes.overPermutation leanSphincs.Rpm.keccakReading leanSphincs.ShakeRead.bytes
    (fun x => leanSphincs.Rpm.shakeReading) leanSphincs.Rpm.scheme
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Rpm.rpmScheme

example (P : leanSphincs.Params) :
    @leanSphincs.Rpm.rpmScheme P =
      leanSphincs.Transfer.SchemeWithTwoHashes.overPermutation leanSphincs.Rpm.keccakReading
        (@leanSphincs.ShakeRead.bytes P) (fun _ ↦ @leanSphincs.Rpm.shakeReading P) (@leanSphincs.Rpm.scheme P) :=
  rfl

/--
info: inductive leanSphincs.ShakeRead : Type
number of parameters: 0
constructors:
leanSphincs.ShakeRead.keys : leanSphincs.ShakeRead
leanSphincs.ShakeRead.chains : leanSphincs.ShakeRead
leanSphincs.ShakeRead.leaves : leanSphincs.ShakeRead
leanSphincs.ShakeRead.surrogates : leanSphincs.ShakeRead
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.ShakeRead

/--
info: def leanSphincs.ShakeRead.bytes : [leanSphincs.Params] → leanSphincs.ShakeRead → ℕ :=
fun [leanSphincs.Params] x =>
  match x with
  | leanSphincs.ShakeRead.keys => leanSphincs.hashBytes + 32
  | leanSphincs.ShakeRead.chains => leanSphincs.hashBytes * leanSphincs.numChains
  | leanSphincs.ShakeRead.leaves => leanSphincs.hashBytes * 2 ^ leanSphincs.forsHeight
  | leanSphincs.ShakeRead.surrogates => leanSphincs.hashBytes * (leanSphincs.totalHeight - leanSphincs.subtreeHeight)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.ShakeRead.bytes

example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .keys = 50 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .chains = 648 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .leaves = 9216 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .surrogates = 234 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .keys = 50 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .chains = 648 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .leaves = 9216 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .surrogates = 0 := rfl

/-! ## The model

Every definition of `Model/`.

The random permutation model (`Model/RandomPermutationModel.lean`): the state of the permutation, the oracles
`π` and `π⁻¹`, their lazy sampling, the run of a computation in the model and its cost in permutation calls. -/

/--
info: @[reducible] def leanSphincs.Model.KeccakState : Type :=
Vector UInt64 25
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.KeccakState

/--
info: inductive leanSphincs.Model.PermutationQuery : Type → Type
number of parameters: 1
constructors:
leanSphincs.Model.PermutationQuery.forward : {S : Type} → S → leanSphincs.Model.PermutationQuery S
leanSphincs.Model.PermutationQuery.inverse : {S : Type} → S → leanSphincs.Model.PermutationQuery S
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.PermutationQuery

/--
info: @[reducible] def leanSphincs.Model.permutationOracleSpec : (S : Type) →
  OracleSpec (leanSphincs.Model.PermutationQuery S) :=
fun S => OracleSpec.ofFn fun x => S
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.permutationOracleSpec

/--
info: @[reducible] def leanSphincs.Model.PermutationEdges : Type → Type :=
fun S => List (S × S)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.PermutationEdges

/--
info: @leanSphincs.Model.forwardLookup : {S : Type} → [DecidableEq S] → leanSphincs.Model.PermutationEdges S → S → Option S
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.Model.forwardLookup

example {S : Type} [DecidableEq S] (x : S) : leanSphincs.Model.forwardLookup ([] : leanSphincs.Model.PermutationEdges S) x = none := rfl
example {S : Type} [DecidableEq S] (a b : S) (E : leanSphincs.Model.PermutationEdges S) (x : S) :
    leanSphincs.Model.forwardLookup ((a, b) :: E) x = if a = x then some b else leanSphincs.Model.forwardLookup E x := rfl

/--
info: @leanSphincs.Model.inverseLookup : {S : Type} → [DecidableEq S] → leanSphincs.Model.PermutationEdges S → S → Option S
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.Model.inverseLookup

example {S : Type} [DecidableEq S] (y : S) : leanSphincs.Model.inverseLookup ([] : leanSphincs.Model.PermutationEdges S) y = none := rfl
example {S : Type} [DecidableEq S] (a b : S) (E : leanSphincs.Model.PermutationEdges S) (y : S) :
    leanSphincs.Model.inverseLookup ((a, b) :: E) y = if b = y then some a else leanSphincs.Model.inverseLookup E y := rfl

/--
info: def leanSphincs.Model.uniformAvoiding : {S : Type} →
  [DecidableEq S] → [Fintype S] → [SampleableType S] → List S → ProbComp S :=
fun {S} [DecidableEq S] [Fintype S] [SampleableType S] excludedPoints =>
  if h : ∃ y, y ∉ excludedPoints then Subtype.val <$> ($ᵗ { y // y ∉ excludedPoints }) else $ᵗ S
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.uniformAvoiding

/--
info: def leanSphincs.Model.lazyRandomPermutation : {S : Type} →
  [DecidableEq S] →
    [Fintype S] →
      [SampleableType S] →
        QueryImpl (leanSphincs.Model.permutationOracleSpec S)
          (StateT (leanSphincs.Model.PermutationEdges S) ProbComp) :=
fun {S} [DecidableEq S] [Fintype S] [SampleableType S] x =>
  match x with
  | leanSphincs.Model.PermutationQuery.forward x =>
    StateT.mk fun E =>
      match leanSphincs.Model.forwardLookup E x with
      | some y => pure (y, E)
      | none => (fun y => (y, (x, y) :: E)) <$> leanSphincs.Model.uniformAvoiding (List.map Prod.snd E)
  | leanSphincs.Model.PermutationQuery.inverse y =>
    StateT.mk fun E =>
      match leanSphincs.Model.inverseLookup E y with
      | some x => pure (x, E)
      | none => (fun x => (x, (x, y) :: E)) <$> leanSphincs.Model.uniformAvoiding (List.map Prod.fst E)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.lazyRandomPermutation

/--
info: def leanSphincs.Model.QueryCostAtMost : {ι : Type} →
  {spec : OracleSpec ι} → {α : Type} → OracleComp spec α → (ι → ℕ) → ℕ → Prop :=
fun {ι} {spec} {α} oa cost Q => oa.IsQueryBound Q (fun t b => cost t ≤ b) fun t b => b - cost t
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.QueryCostAtMost

/--
info: @[reducible] def leanSphincs.Model.RandomPermutationOracles : OracleSpec
  (ℕ ⊕ leanSphincs.Model.PermutationQuery leanSphincs.Model.KeccakState) :=
unifSpec + leanSphincs.Model.permutationOracleSpec leanSphincs.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.RandomPermutationOracles

/--
info: def leanSphincs.Model.permutationCallCost : leanSphincs.Model.RandomPermutationOracles.Domain → ℕ :=
fun x =>
  match x with
  | Sum.inl val => 0
  | Sum.inr val => 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.permutationCallCost

/--
info: def leanSphincs.Model.queryPermutation : leanSphincs.Model.KeccakState →
  OracleComp leanSphincs.Model.RandomPermutationOracles leanSphincs.Model.KeccakState :=
fun x => liftM (OracleSpec.query (Sum.inr (leanSphincs.Model.PermutationQuery.forward x)))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.queryPermutation

/--
info: def leanSphincs.Model.lazyRandomPermutationOracles : QueryImpl leanSphincs.Model.RandomPermutationOracles
  (StateT (leanSphincs.Model.PermutationEdges leanSphincs.Model.KeccakState) ProbComp) :=
fun x =>
  match x with
  | Sum.inl n => liftM (liftM (OracleSpec.query n))
  | Sum.inr q => leanSphincs.Model.lazyRandomPermutation q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.lazyRandomPermutationOracles

/--
info: def leanSphincs.Model.runWithRandomPermutation : {α : Type} →
  OracleComp leanSphincs.Model.RandomPermutationOracles α → ProbComp α :=
fun {α} game => (simulateQ leanSphincs.Model.lazyRandomPermutationOracles game).run' []
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.runWithRandomPermutation

/-! A signature scheme over the model's oracles (`Model/SignatureScheme.lean`). -/

/--
info: structure leanSphincs.Model.SignatureScheme (Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type) :
  Type
number of parameters: 6
fields:
  leanSphincs.Model.SignatureScheme.sampleSeed : ProbComp Seed
  leanSphincs.Model.SignatureScheme.generateKeys : Seed →
      OracleComp leanSphincs.Model.RandomPermutationOracles (PublicKey × SecretKey)
  leanSphincs.Model.SignatureScheme.sign : SecretKey →
      SigningRequest → OracleComp leanSphincs.Model.RandomPermutationOracles SigningResponse
  leanSphincs.Model.SignatureScheme.verify : PublicKey →
      Forgery → OracleComp leanSphincs.Model.RandomPermutationOracles Bool
  leanSphincs.Model.SignatureScheme.winningCondition : (OracleSpec.ofFn fun x => SigningResponse).QueryLog →
      Forgery → Bool
constructor:
  leanSphincs.Model.SignatureScheme.mk {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type}
    (sampleSeed : ProbComp Seed)
    (generateKeys : Seed → OracleComp leanSphincs.Model.RandomPermutationOracles (PublicKey × SecretKey))
    (sign : SecretKey → SigningRequest → OracleComp leanSphincs.Model.RandomPermutationOracles SigningResponse)
    (verify : PublicKey → Forgery → OracleComp leanSphincs.Model.RandomPermutationOracles Bool)
    (winningCondition : (OracleSpec.ofFn fun x => SigningResponse).QueryLog → Forgery → Bool) :
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.SignatureScheme

/-! Correctness (`Model/Correctness.lean`). -/

/--
info: def leanSphincs.Model.roundTrip : {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery →
    (SigningRequest → SigningResponse → Option Forgery) →
      Seed → SigningRequest → OracleComp leanSphincs.Model.RandomPermutationOracles Bool :=
fun {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery} scheme claim seed request => do
  let __x ← scheme.generateKeys seed
  match __x with
    | (publicKey, secretKey) => do
      let response ← scheme.sign secretKey request
      match claim request response with
        | some forgery => scheme.verify publicKey forgery
        | none => pure true
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.roundTrip

/--
info: def leanSphincs.Model.Correct : {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery →
    (SigningRequest → SigningResponse → Option Forgery) → Prop :=
fun {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery} scheme claim =>
  ∀ (seed : Seed) (request : SigningRequest),
    Pr{let accepted ←
            leanSphincs.Model.runWithRandomPermutation
                (leanSphincs.Model.roundTrip scheme claim seed request)}[accepted = true] =
      1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Correct

/-! Strong unforgeability (`Model/SufCma.lean`): the game, the adversary's two costs (its calls of `π` and
`π⁻¹`, its signing requests) and the notion: probability at most `(q + slack) · 2^-securityBits`. -/

/--
info: def leanSphincs.Model.forgeryGame : {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery →
    (PublicKey →
        OracleComp (leanSphincs.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => SigningResponse) Forgery) →
      OracleComp leanSphincs.Model.RandomPermutationOracles Bool :=
fun {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery} scheme adversary => do
  let seed ← liftM scheme.sampleSeed
  let __x ← scheme.generateKeys seed
  match __x with
    | (pk, secretKey) => do
      let __x ←
        (simulateQ
              (QueryImpl.ofLift leanSphincs.Model.RandomPermutationOracles
                  (WriterT (OracleSpec.ofFn fun x => SigningResponse).QueryLog
                    (OracleComp leanSphincs.Model.RandomPermutationOracles)) +
                QueryImpl.withLogging (scheme.sign secretKey))
              (adversary pk)).run
      match __x with
        | (forgery, log) => do
          let verified ← scheme.verify pk forgery
          pure (scheme.winningCondition log forgery && verified)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.forgeryGame

/--
info: def leanSphincs.Model.adversaryPermutationCost : {SigningRequest : Type} →
  leanSphincs.Model.RandomPermutationOracles.Domain ⊕ SigningRequest → ℕ :=
fun {SigningRequest} x =>
  match x with
  | Sum.inl t => leanSphincs.Model.permutationCallCost t
  | Sum.inr val => 0
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.adversaryPermutationCost

/--
info: def leanSphincs.Model.signingRequestCost : {SigningRequest : Type} →
  leanSphincs.Model.RandomPermutationOracles.Domain ⊕ SigningRequest → ℕ :=
fun {SigningRequest} x =>
  match x with
  | Sum.inl val => 0
  | Sum.inr val => 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.signingRequestCost

/--
info: def leanSphincs.Model.StronglyUnforgeable : {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery →
    ℕ → ℕ → ℕ → Prop :=
fun {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery} scheme maxSignings slack securityBits =>
  ∀ (q : ℕ)
    (adversary :
      PublicKey →
        OracleComp (leanSphincs.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => SigningResponse) Forgery),
    (∀ (pk : PublicKey),
        leanSphincs.Model.QueryCostAtMost (adversary pk) leanSphincs.Model.adversaryPermutationCost q) →
      (∀ (pk : PublicKey),
          leanSphincs.Model.QueryCostAtMost (adversary pk) leanSphincs.Model.signingRequestCost maxSignings) →
        Pr{let b ←
                leanSphincs.Model.runWithRandomPermutation (leanSphincs.Model.forgeryGame scheme adversary)}[b = true] ≤
          (↑q + ↑slack) * 2⁻¹ ^ securityBits
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.StronglyUnforgeable

/-! ## The parameters of the two keys -/

example : @leanSphincs.Params.signatureLimit leanSphincs.standardUsersKey = 715800 := rfl
example : @leanSphincs.Params.totalHeight leanSphincs.standardUsersKey = 34 := rfl
example : @leanSphincs.Params.numLayers leanSphincs.standardUsersKey = 3 := rfl
example : @leanSphincs.Params.lowerHeight leanSphincs.standardUsersKey = 6 := rfl
example : @leanSphincs.Params.subtreeHeight leanSphincs.standardUsersKey = 21 := rfl
example : @leanSphincs.Params.forsTrees leanSphincs.standardUsersKey = 18 := rfl
example : @leanSphincs.Params.forsHeight leanSphincs.standardUsersKey = 9 := rfl
example : @leanSphincs.Params.hashBytes leanSphincs.standardUsersKey = 18 := rfl
example : @leanSphincs.Params.numChains leanSphincs.standardUsersKey = 36 := rfl
example : @leanSphincs.Params.winternitzBits leanSphincs.standardUsersKey = 4 := rfl
example : @leanSphincs.Params.targetSum leanSphincs.standardUsersKey = 340 := rfl

example : @leanSphincs.Params.signatureLimit leanSphincs.automatedUsersKey = 1480000000 := rfl
example : @leanSphincs.Params.totalHeight leanSphincs.automatedUsersKey = 34 := rfl
example : @leanSphincs.Params.numLayers leanSphincs.automatedUsersKey = 3 := rfl
example : @leanSphincs.Params.lowerHeight leanSphincs.automatedUsersKey = 6 := rfl
example : @leanSphincs.Params.subtreeHeight leanSphincs.automatedUsersKey = 34 := rfl
example : @leanSphincs.Params.forsTrees leanSphincs.automatedUsersKey = 18 := rfl
example : @leanSphincs.Params.forsHeight leanSphincs.automatedUsersKey = 9 := rfl
example : @leanSphincs.Params.hashBytes leanSphincs.automatedUsersKey = 18 := rfl
example : @leanSphincs.Params.numChains leanSphincs.automatedUsersKey = 36 := rfl
example : @leanSphincs.Params.winternitzBits leanSphincs.automatedUsersKey = 4 := rfl
example : @leanSphincs.Params.targetSum leanSphincs.automatedUsersKey = 340 := rfl

example : leanSphincs.messageBits = 288 := rfl

/-! ## Signature size, verification and key generation at the two keys

Bytes of a signature; Keccak-f permutations of an accepted verification; Keccak-f permutations of key
generation (over the two hashes of the scheme, on any answer function of both) and its hash calls
(`Proof/Configurations.lean`). -/

example (signature : @leanSphincs.Signature leanSphincs.standardUsersKey) :
    (@leanSphincs.serializeSignature leanSphincs.standardUsersKey signature).length = 5826 :=
  @leanSphincs.Configurations.size_h34 leanSphincs.standardUsersKey rfl rfl rfl rfl signature

example (f : QueryImpl leanSphincs.HashSpec Id) (pk : @leanSphincs.PublicKey leanSphincs.standardUsersKey)
    (message : leanSphincs.Message) (signature : @leanSphincs.Signature leanSphincs.standardUsersKey)
    (haccept : evalWithAnswerFn f (@leanSphincs.Concrete.verify leanSphincs.standardUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ pk message signature) = true) :
    @leanSphincs.Cost.verifyCompressions leanSphincs.standardUsersKey f pk message signature = 839 :=
  @leanSphincs.Configurations.keccak256_h34 leanSphincs.standardUsersKey rfl rfl rfl rfl f pk message signature haccept

example (f : QueryImpl (@leanSphincs.SchemeHashSpec leanSphincs.standardUsersKey) Id)
    (seed : leanSphincs.MasterSeed) :
    @leanSphincs.Cost.permutations leanSphincs.standardUsersKey _ f
      (@leanSphincs.Seeded.keygenFromSeed leanSphincs.standardUsersKey
        (OracleComp (@leanSphincs.SchemeHashSpec leanSphincs.standardUsersKey)) _ _ _ seed) = 282639 :=
  @leanSphincs.Configurations.keygen_h34_b21 leanSphincs.standardUsersKey rfl rfl rfl rfl f seed

example (T : @leanSphincs.ShakeTable leanSphincs.standardUsersKey) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) :
    leanSphincs.Security.Prefix.hashCalls f (@leanSphincs.Seeded.keygenFromSeed leanSphincs.standardUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ _ seed) = 278030 :=
  @leanSphincs.Configurations.keygenCalls_h34_b21 leanSphincs.standardUsersKey T rfl rfl rfl rfl f seed

example (signature : @leanSphincs.Signature leanSphincs.automatedUsersKey) :
    (@leanSphincs.serializeSignature leanSphincs.automatedUsersKey signature).length = 5826 :=
  @leanSphincs.Configurations.size_h34 leanSphincs.automatedUsersKey rfl rfl rfl rfl signature

example (f : QueryImpl leanSphincs.HashSpec Id) (pk : @leanSphincs.PublicKey leanSphincs.automatedUsersKey)
    (message : leanSphincs.Message) (signature : @leanSphincs.Signature leanSphincs.automatedUsersKey)
    (haccept : evalWithAnswerFn f (@leanSphincs.Concrete.verify leanSphincs.automatedUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ pk message signature) = true) :
    @leanSphincs.Cost.verifyCompressions leanSphincs.automatedUsersKey f pk message signature = 839 :=
  @leanSphincs.Configurations.keccak256_h34 leanSphincs.automatedUsersKey rfl rfl rfl rfl f pk message signature haccept

example (f : QueryImpl (@leanSphincs.SchemeHashSpec leanSphincs.automatedUsersKey) Id)
    (seed : leanSphincs.MasterSeed) :
    @leanSphincs.Cost.permutations leanSphincs.automatedUsersKey _ f
      (@leanSphincs.Seeded.keygenFromSeed leanSphincs.automatedUsersKey
        (OracleComp (@leanSphincs.SchemeHashSpec leanSphincs.automatedUsersKey)) _ _ _ seed) = 2315255808 :=
  @leanSphincs.Configurations.keygen_h34_b34 leanSphincs.automatedUsersKey rfl rfl rfl rfl f seed

example (T : @leanSphincs.ShakeTable leanSphincs.automatedUsersKey) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) :
    leanSphincs.Security.Prefix.hashCalls f (@leanSphincs.Seeded.keygenFromSeed leanSphincs.automatedUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ _ seed) = 2277507072 :=
  @leanSphincs.Configurations.keygenCalls_h34_b34 leanSphincs.automatedUsersKey T rfl rfl rfl rfl f seed

/-! ## The kernel checks every proof

The options of `lakefile.toml` apply to every module of the library, this one included: the command fails
if they, or the command line, turn the kernel's type checking off. -/

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
