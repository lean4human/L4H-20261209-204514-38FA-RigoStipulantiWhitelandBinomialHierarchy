import Mathlib

/- The factor and profile definitions follow TrureTuring (Apache-2.0),
   D5/S1/Words/Complexity/{MorseHedlund,VivionBinomialConverseFails}.lean at
   0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5. -/

/-- The length-`n` contiguous factor at starting index `i`. -/
def RigoStipulantiWhitelandC.wordFactor {A : Type*} (word : Nat → A)
    (n i : Nat) : Fin n → A :=
  fun k => word (i + k)

/-- The distinct occurring factors of length `n`. -/
noncomputable def RigoStipulantiWhitelandC.wordFactorSet {A : Type*} [Fintype A]
    (word : Nat → A) (n : Nat) : Finset (Fin n → A) := by
  classical
  exact Finset.univ.filter fun w => ∃ i, w = RigoStipulantiWhitelandC.wordFactor word n i

/-- The number of increasing position selections in the second list spelling the first list. -/
def RigoStipulantiWhitelandC.scatteredCount {A : Type*} [DecidableEq A] : List A → List A → Nat
  | [], _ => 1
  | _ :: _, [] => 0
  | letter :: pattern, first :: source =>
      RigoStipulantiWhitelandC.scatteredCount (letter :: pattern) source +
        if letter = first then RigoStipulantiWhitelandC.scatteredCount pattern source else 0

/-- The scattered subword counts for all patterns of length at most `k`. -/
def RigoStipulantiWhitelandC.binomialProfile {A : Type*} [DecidableEq A] {n : Nat}
    (k : Nat) (factor : Fin n → A) :
    (length : Fin (k + 1)) → (Fin length.val → A) → Nat :=
  fun _ pattern => RigoStipulantiWhitelandC.scatteredCount (List.ofFn pattern) (List.ofFn factor)

/-- The number of binomial equivalence classes among the occurring factors. -/
noncomputable def RigoStipulantiWhitelandC.binomialAt {A : Type*} [Fintype A] [DecidableEq A]
    (word : Nat → A) (k n : Nat) : Nat := by
  classical
  exact ((RigoStipulantiWhitelandC.wordFactorSet word n).image
    (RigoStipulantiWhitelandC.binomialProfile k)).card

/-- The number of distinct occurring factors of length `n`. -/
noncomputable def RigoStipulantiWhitelandC.factorComplexity (word : Nat → Fin 4) (n : Nat) : Nat :=
  (RigoStipulantiWhitelandC.wordFactorSet word n).card

/-- Question C in arXiv:2201.04603v2, for levels at least two and with four available letters. -/
def wishpool_target_prop : Prop :=
  ∀ ell : Nat, 2 ≤ ell → ∃ word : Nat → Fin 4,
    (∀ bound : Nat, ∃ n : Nat, bound < RigoStipulantiWhitelandC.binomialAt word 1 n) ∧
    (∀ j : Nat, 1 ≤ j → j < ell →
      Set.Infinite {n | RigoStipulantiWhitelandC.binomialAt word j n <
        RigoStipulantiWhitelandC.binomialAt word (j + 1) n}) ∧
    (∀ n : Nat, RigoStipulantiWhitelandC.binomialAt word ell n =
      RigoStipulantiWhitelandC.factorComplexity word n)
