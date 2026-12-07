import leanSphincs

/-!
A check, not an assumption: this file adds no axiom and no declaration, only anonymous `example`s. It fails
to build if a headline theorem (`Statements/`), a security definition it is stated with (`Model/`) or a
parameter of one of the two keys is not the one written here: Lean compares each with the text below.
`#check` and `#print` do not show instance arguments (the key): the `example`s write the key at every place.
-/

/-! ## The nine headline theorems -/

/-- info: leanSphincs.hardwareWallet : leanSphincs.SecurityBits leanSphincs.hardwareWalletKey 143 -/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.hardwareWallet

/-- info: leanSphincs.bots : leanSphincs.SecurityBits leanSphincs.botsKey 143 -/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.bots

/-- info: leanSphincs.hardwareWallet_rpm : leanSphincs.SecurityBitsRpm leanSphincs.hardwareWalletKey 143 -/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.hardwareWallet_rpm

/-- info: leanSphincs.bots_rpm : leanSphincs.SecurityBitsRpm leanSphincs.botsKey 143 -/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.bots_rpm

/--
info: leanSphincs.hardwareWallet_rpmAdv : leanSphincs.StronglyUnforgeableRpm leanSphincs.hardwareWalletKey (2 ^ 54) 143
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.hardwareWallet_rpmAdv

/-- info: leanSphincs.bots_rpmAdv : leanSphincs.StronglyUnforgeableRpm leanSphincs.botsKey (2 ^ 65) 143 -/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.bots_rpmAdv

/--
info: leanSphincs.costsHardwareWallet : leanSphincs.Rpm.Cost.keygenCost = 283162 ∧
  leanSphincs.Rpm.Cost.signCost = 17180335052 ∧ leanSphincs.Rpm.Cost.verifierCost = 1891
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.costsHardwareWallet

/--
info: leanSphincs.costsBots : leanSphincs.Rpm.Cost.keygenCost = 2319450112 ∧
  leanSphincs.Rpm.Cost.signCost = 19499502028 ∧ leanSphincs.Rpm.Cost.verifierCost = 1891
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.costsBots

/--
info: @leanSphincs.correctness : ∀ [inst : leanSphincs.Params] [inst_1 : leanSphincs.ShakeTable]
  (f : QueryImpl leanSphincs.HashSpec Id) (seed : leanSphincs.MasterSeed) (publicKey : leanSphincs.PublicKey)
  (secretKey : leanSphincs.Seeded.SecretKey) (message : leanSphincs.Message) (signature : leanSphincs.Signature),
  evalWithAnswerFn f (leanSphincs.Seeded.keygenFromSeed seed) = (publicKey, secretKey) →
    evalWithAnswerFn f (leanSphincs.Seeded.sign secretKey message) = some signature →
      evalWithAnswerFn f (leanSphincs.Concrete.verify publicKey message signature) = true
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.correctness

/-! The costs of the two keys and correctness, with the key written at every place it is an argument. -/

example : @leanSphincs.Rpm.Cost.keygenCost leanSphincs.hardwareWalletKey = 283162 := leanSphincs.costsHardwareWallet.1
example : @leanSphincs.Rpm.Cost.signCost leanSphincs.hardwareWalletKey = 17180335052 := leanSphincs.costsHardwareWallet.2.1
example : @leanSphincs.Rpm.Cost.verifierCost leanSphincs.hardwareWalletKey = 1891 := leanSphincs.costsHardwareWallet.2.2
example : @leanSphincs.Rpm.Cost.keygenCost leanSphincs.botsKey = 2319450112 := leanSphincs.costsBots.1
example : @leanSphincs.Rpm.Cost.signCost leanSphincs.botsKey = 19499502028 := leanSphincs.costsBots.2.1
example : @leanSphincs.Rpm.Cost.verifierCost leanSphincs.botsKey = 1891 := leanSphincs.costsBots.2.2

example (P : leanSphincs.Params) (T : @leanSphincs.ShakeTable P) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) (publicKey : @leanSphincs.PublicKey P)
    (secretKey : @leanSphincs.Seeded.SecretKey P) (message : leanSphincs.Message) (signature : @leanSphincs.Signature P)
    (hkey : evalWithAnswerFn f
      (@leanSphincs.Seeded.keygenFromSeed P (OracleComp leanSphincs.HashSpec) _ _ _ seed) = (publicKey, secretKey))
    (hsign : evalWithAnswerFn f
      (@leanSphincs.Seeded.sign P (OracleComp leanSphincs.HashSpec) _ _ _ secretKey message) = some signature) :
    evalWithAnswerFn f
      (@leanSphincs.Concrete.verify P (OracleComp leanSphincs.HashSpec) _ _ publicKey message signature) = true :=
  @leanSphincs.correctness P T f seed publicKey secretKey message signature hkey hsign

/-! ## The security definitions

Random-oracle model: probability at most `q / 2^bits`, `q` the hash calls of the whole run. -/

/--
info: @[reducible] def leanSphincs.SecurityBits : leanSphincs.Params → ℕ → Prop :=
fun P bits => leanSphincs.Game.HasClassicalSecurityBits bits
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.SecurityBits

example (P : leanSphincs.Params) (bits : Nat) :
    leanSphincs.SecurityBits P bits = @leanSphincs.Game.HasClassicalSecurityBits P bits :=
  rfl

/--
info: def leanSphincs.Game.HasClassicalSecurityBits : [leanSphincs.Params] → ℕ → Prop :=
fun [leanSphincs.Params] bits =>
  ∀ (q : ℕ),
    1 ≤ q →
      ∀ (adversary : leanSphincs.Game.Adversary),
        leanSphincs.Game.HasHashQueryBound adversary q → leanSphincs.Game.forgeAdvantage adversary ≤ ↑q / ↑(2 ^ bits)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Game.HasClassicalSecurityBits

example (P : leanSphincs.Params) (bits : Nat) :
    @leanSphincs.Game.HasClassicalSecurityBits P bits =
      ∀ q : Nat, 1 ≤ q → ∀ adversary : @leanSphincs.Game.Adversary P,
        @leanSphincs.Game.HasHashQueryBound P adversary q →
          @leanSphincs.Game.forgeAdvantage P adversary ≤ (q : ENNReal) / ((2 ^ bits : Nat) : ENNReal) :=
  rfl

/--
info: def leanSphincs.Game.HasHashQueryBound : [inst : leanSphincs.Params] → leanSphincs.Game.Adversary → ℕ → Prop :=
fun [leanSphincs.Params] adversary q => ∀ result ∈ support (leanSphincs.Game.experiment adversary), result.2 ≤ q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Game.HasHashQueryBound

example (P : leanSphincs.Params) (adversary : @leanSphincs.Game.Adversary P) (q : Nat) :
    @leanSphincs.Game.HasHashQueryBound P adversary q =
      ∀ result ∈ support (@leanSphincs.Game.experiment P adversary), result.2 ≤ q :=
  rfl

/--
info: def leanSphincs.Game.forgeAdvantage : [inst : leanSphincs.Params] → leanSphincs.Game.Adversary → ENNReal :=
fun [leanSphincs.Params] adversary => Pr{let result ← leanSphincs.Game.experiment adversary}[result.1 = true]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Game.forgeAdvantage

example (P : leanSphincs.Params) (adversary : @leanSphincs.Game.Adversary P) :
    @leanSphincs.Game.forgeAdvantage P adversary =
      Pr{let result ← @leanSphincs.Game.experiment P adversary}[result.1 = true] :=
  rfl

/-! Random-permutation model: probability at most `Q / 2^bits + Q^2 / 2^509`, `Q` the calls of `π` and `π⁻¹` of
the whole game; in the adversary's own calls `q`, at most `(q + slack) · 2^-bits`. -/

/--
info: def leanSphincs.SecurityBitsRpm : leanSphincs.Params → ℕ → Prop :=
fun P bits =>
  ∃ (hshake : leanSphincs.shakeOutputBits = 8 * 126),
    ∀ (Q : ℕ),
      1 ≤ Q →
        ∀
          (adversary :
            leanSphincs.PublicKey →
              OracleComp (Common.RandomPermutationOracles + OracleSpec.ofFn fun x => Option leanSphincs.Signature)
                leanSphincs.Forgery),
          Common.QueryCostAtMost (Common.SufCma.forgeryGame (leanSphincs.Rpm.rpmScheme hshake) adversary)
              Common.permutationCallCost Q →
            Pr{let b ←
                    Common.runWithRandomPermutation
                        (Common.SufCma.forgeryGame (leanSphincs.Rpm.rpmScheme hshake) adversary)}[b = true] ≤
              ↑Q / ↑(2 ^ bits) + ↑Q ^ 2 / 2 ^ 509
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.SecurityBitsRpm

example (P : leanSphincs.Params) (bits : Nat) :
    leanSphincs.SecurityBitsRpm P bits =
      ∃ hshake : @leanSphincs.shakeOutputBits P = 8 * 126, ∀ Q : Nat, 1 ≤ Q →
        ∀ adversary : @leanSphincs.PublicKey P → OracleComp (Common.RandomPermutationOracles +
            OracleSpec.ofFn fun _ : leanSphincs.Message => Option (@leanSphincs.Signature P)) (@leanSphincs.Forgery P),
          Common.QueryCostAtMost (Common.SufCma.forgeryGame (@leanSphincs.Rpm.rpmScheme P hshake) adversary)
              Common.permutationCallCost Q →
            Pr{let b ← Common.runWithRandomPermutation
                (Common.SufCma.forgeryGame (@leanSphincs.Rpm.rpmScheme P hshake) adversary)}[b = true] ≤
              (Q : ENNReal) / ((2 ^ bits : Nat) : ENNReal) + (Q : ENNReal) ^ 2 / 2 ^ 509 :=
  rfl

/--
info: def leanSphincs.StronglyUnforgeableRpm : leanSphincs.Params → ℕ → ℕ → Prop :=
fun P slack bits =>
  ∃ (hshake : leanSphincs.shakeOutputBits = 8 * 126),
    Common.SufCma.StronglyUnforgeable (leanSphincs.Rpm.rpmScheme hshake) leanSphincs.signatureLimit slack bits
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.StronglyUnforgeableRpm

example (P : leanSphincs.Params) (slack bits : Nat) :
    leanSphincs.StronglyUnforgeableRpm P slack bits =
      ∃ hshake : @leanSphincs.shakeOutputBits P = 8 * 126, Common.SufCma.StronglyUnforgeable
        (@leanSphincs.Rpm.rpmScheme P hshake) (@leanSphincs.Params.signatureLimit P) slack bits :=
  rfl

/--
info: def Common.SufCma.StronglyUnforgeable : {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type} →
  Common.SufCma.Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery → ℕ → ℕ → ℕ → Prop :=
fun {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery} scheme maxSignings slack securityBits =>
  ∀ (q : ℕ)
    (adversary :
      PublicKey → OracleComp (Common.RandomPermutationOracles + OracleSpec.ofFn fun x => SigningResponse) Forgery),
    (∀ (pk : PublicKey), Common.QueryCostAtMost (adversary pk) Common.SufCma.adversaryPermutationCost q) →
      (∀ (pk : PublicKey), Common.QueryCostAtMost (adversary pk) Common.SufCma.signingRequestCost maxSignings) →
        Pr{let b ← Common.runWithRandomPermutation (Common.SufCma.forgeryGame scheme adversary)}[b = true] ≤
          (↑q + ↑slack) * 2⁻¹ ^ securityBits
-/
#guard_msgs (whitespace := lax) in
#print Common.SufCma.StronglyUnforgeable

/--
info: def Common.QueryCostAtMost : {ι : Type} → {spec : OracleSpec ι} → {α : Type} → OracleComp spec α → (ι → ℕ) → ℕ → Prop :=
fun {ι} {spec} {α} oa cost Q => oa.IsQueryBound Q (fun t b => cost t ≤ b) fun t b => b - cost t
-/
#guard_msgs (whitespace := lax) in
#print Common.QueryCostAtMost

/--
info: def Common.permutationCallCost : Common.RandomPermutationOracles.Domain → ℕ :=
fun x =>
  match x with
  | Sum.inl val => 0
  | Sum.inr val => 1
-/
#guard_msgs (whitespace := lax) in
#print Common.permutationCallCost

/--
info: def Common.SufCma.adversaryPermutationCost : {SigningRequest : Type} →
  Common.RandomPermutationOracles.Domain ⊕ SigningRequest → ℕ :=
fun {SigningRequest} x =>
  match x with
  | Sum.inl t => Common.permutationCallCost t
  | Sum.inr val => 0
-/
#guard_msgs (whitespace := lax) in
#print Common.SufCma.adversaryPermutationCost

/--
info: def Common.SufCma.signingRequestCost : {SigningRequest : Type} →
  Common.RandomPermutationOracles.Domain ⊕ SigningRequest → ℕ :=
fun {SigningRequest} x =>
  match x with
  | Sum.inl val => 0
  | Sum.inr val => 1
-/
#guard_msgs (whitespace := lax) in
#print Common.SufCma.signingRequestCost

/-! ## The parameters of the two keys -/

example : @leanSphincs.Params.signatureLimit leanSphincs.hardwareWalletKey = 715800 := rfl
example : @leanSphincs.Params.totalHeight leanSphincs.hardwareWalletKey = 34 := rfl
example : @leanSphincs.Params.numLayers leanSphincs.hardwareWalletKey = 3 := rfl
example : @leanSphincs.Params.lowerHeight leanSphincs.hardwareWalletKey = 6 := rfl
example : @leanSphincs.Params.subtreeHeight leanSphincs.hardwareWalletKey = 21 := rfl
example : @leanSphincs.Params.forsTrees leanSphincs.hardwareWalletKey = 18 := rfl
example : @leanSphincs.Params.forsHeight leanSphincs.hardwareWalletKey = 9 := rfl
example : @leanSphincs.Params.hashBytes leanSphincs.hardwareWalletKey = 18 := rfl
example : @leanSphincs.Params.numChains leanSphincs.hardwareWalletKey = 36 := rfl
example : @leanSphincs.Params.winternitzBits leanSphincs.hardwareWalletKey = 4 := rfl
example : @leanSphincs.Params.targetSum leanSphincs.hardwareWalletKey = 340 := rfl

example : @leanSphincs.Params.signatureLimit leanSphincs.botsKey = 1480000000 := rfl
example : @leanSphincs.Params.totalHeight leanSphincs.botsKey = 34 := rfl
example : @leanSphincs.Params.numLayers leanSphincs.botsKey = 3 := rfl
example : @leanSphincs.Params.lowerHeight leanSphincs.botsKey = 6 := rfl
example : @leanSphincs.Params.subtreeHeight leanSphincs.botsKey = 34 := rfl
example : @leanSphincs.Params.forsTrees leanSphincs.botsKey = 18 := rfl
example : @leanSphincs.Params.forsHeight leanSphincs.botsKey = 9 := rfl
example : @leanSphincs.Params.hashBytes leanSphincs.botsKey = 18 := rfl
example : @leanSphincs.Params.numChains leanSphincs.botsKey = 36 := rfl
example : @leanSphincs.Params.winternitzBits leanSphincs.botsKey = 4 := rfl
example : @leanSphincs.Params.targetSum leanSphincs.botsKey = 340 := rfl

example : leanSphincs.messageBits = 288 := rfl

/-! ## Signature size, verification and key generation at the two keys

Bytes of a signature; Keccak-f permutations of an accepted verification; Keccak-f permutations and hash
calls of key generation (`Proof/Configurations.lean`). -/

example (signature : @leanSphincs.Signature leanSphincs.hardwareWalletKey) :
    (@leanSphincs.serializeSignature leanSphincs.hardwareWalletKey signature).length = 5826 :=
  @leanSphincs.Configurations.size_h34 leanSphincs.hardwareWalletKey rfl rfl rfl rfl signature

example (f : QueryImpl leanSphincs.HashSpec Id) (pk : @leanSphincs.PublicKey leanSphincs.hardwareWalletKey)
    (message : leanSphincs.Message) (signature : @leanSphincs.Signature leanSphincs.hardwareWalletKey)
    (haccept : evalWithAnswerFn f (@leanSphincs.Concrete.verify leanSphincs.hardwareWalletKey
      (OracleComp leanSphincs.HashSpec) _ _ pk message signature) = true) :
    @leanSphincs.Cost.verifyCompressions leanSphincs.hardwareWalletKey f pk message signature = 839 :=
  @leanSphincs.Configurations.keccak256_h34 leanSphincs.hardwareWalletKey rfl rfl rfl rfl f pk message signature haccept

example (T : @leanSphincs.ShakeTable leanSphincs.hardwareWalletKey) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) :
    leanSphincs.Cost.compressions f (@leanSphincs.Seeded.keygenFromSeed leanSphincs.hardwareWalletKey
      (OracleComp leanSphincs.HashSpec) _ _ _ seed) = 283162 :=
  @leanSphincs.Configurations.keygen_h34_b21 leanSphincs.hardwareWalletKey T rfl rfl rfl rfl f seed

example (T : @leanSphincs.ShakeTable leanSphincs.hardwareWalletKey) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) :
    leanSphincs.Security.Prefix.hashCalls f (@leanSphincs.Seeded.keygenFromSeed leanSphincs.hardwareWalletKey
      (OracleComp leanSphincs.HashSpec) _ _ _ seed) = 280602 :=
  @leanSphincs.Configurations.keygenCalls_h34_b21 leanSphincs.hardwareWalletKey T rfl rfl rfl rfl f seed

example (signature : @leanSphincs.Signature leanSphincs.botsKey) :
    (@leanSphincs.serializeSignature leanSphincs.botsKey signature).length = 5826 :=
  @leanSphincs.Configurations.size_h34 leanSphincs.botsKey rfl rfl rfl rfl signature

example (f : QueryImpl leanSphincs.HashSpec Id) (pk : @leanSphincs.PublicKey leanSphincs.botsKey)
    (message : leanSphincs.Message) (signature : @leanSphincs.Signature leanSphincs.botsKey)
    (haccept : evalWithAnswerFn f (@leanSphincs.Concrete.verify leanSphincs.botsKey
      (OracleComp leanSphincs.HashSpec) _ _ pk message signature) = true) :
    @leanSphincs.Cost.verifyCompressions leanSphincs.botsKey f pk message signature = 839 :=
  @leanSphincs.Configurations.keccak256_h34 leanSphincs.botsKey rfl rfl rfl rfl f pk message signature haccept

example (T : @leanSphincs.ShakeTable leanSphincs.botsKey) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) :
    leanSphincs.Cost.compressions f (@leanSphincs.Seeded.keygenFromSeed leanSphincs.botsKey
      (OracleComp leanSphincs.HashSpec) _ _ _ seed) = 2319450112 :=
  @leanSphincs.Configurations.keygen_h34_b34 leanSphincs.botsKey T rfl rfl rfl rfl f seed

example (T : @leanSphincs.ShakeTable leanSphincs.botsKey) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) :
    leanSphincs.Security.Prefix.hashCalls f (@leanSphincs.Seeded.keygenFromSeed leanSphincs.botsKey
      (OracleComp leanSphincs.HashSpec) _ _ _ seed) = 2298478592 :=
  @leanSphincs.Configurations.keygenCalls_h34_b34 leanSphincs.botsKey T rfl rfl rfl rfl f seed

/-! ## The kernel checks every proof

The options of `lakefile.toml` apply to every module of the library, this one included: the command fails
if they, or the command line, turn the kernel's type checking off. -/

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
