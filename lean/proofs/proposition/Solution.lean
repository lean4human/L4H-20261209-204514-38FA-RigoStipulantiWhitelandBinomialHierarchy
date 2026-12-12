-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S1.Words.Complexity.ThueMorseFactorRigidity

open D5.S1.Words.Complexity

namespace RigoStipulantiWhitelandC

private theorem wordFactorSet_eq (word : Nat → Fin 4) (n : Nat) :
    RigoStipulantiWhitelandC.wordFactorSet word n =
      D5.S1.Words.Complexity.wordFactorSet word n := by
  classical
  apply Finset.ext
  intro factor
  simp only [RigoStipulantiWhitelandC.wordFactorSet,
    D5.S1.Words.Complexity.wordFactorSet, Finset.mem_filter, Finset.mem_univ, true_and,
    RigoStipulantiWhitelandC.wordFactor, D5.S1.Words.Complexity.wordFactor]

private theorem scatteredCount_eq (pattern source : List (Fin 4)) :
    RigoStipulantiWhitelandC.scatteredCount pattern source =
      VivionBinomialConverseFails.scatteredCount pattern source := by
  induction source generalizing pattern with
  | nil =>
      cases pattern <;>
        simp only [RigoStipulantiWhitelandC.scatteredCount,
          VivionBinomialConverseFails.scatteredCount]
  | cons first source ih =>
      cases pattern <;>
        simp only [RigoStipulantiWhitelandC.scatteredCount,
          VivionBinomialConverseFails.scatteredCount, ih]

private theorem binomialProfile_eq {n : Nat} (k : Nat) (factor : Fin n → Fin 4) :
    RigoStipulantiWhitelandC.binomialProfile k factor =
      VivionBinomialConverseFails.binomialProfile k factor := by
  funext length pattern
  simpa only [RigoStipulantiWhitelandC.binomialProfile,
    VivionBinomialConverseFails.binomialProfile] using
    scatteredCount_eq (List.ofFn pattern) (List.ofFn factor)

private theorem binomialAt_eq (word : Nat → Fin 4) (k n : Nat) :
    RigoStipulantiWhitelandC.binomialAt word k n =
      ThueMorseFactorRigidity.binomialAt word k n := by
  unfold RigoStipulantiWhitelandC.binomialAt ThueMorseFactorRigidity.binomialAt
    VivionBinomialConverseFails.binomialComplexity
  apply congrArg Finset.card
  apply Finset.ext
  intro profile
  simp only [Finset.mem_image, wordFactorSet_eq, binomialProfile_eq]

private theorem factorComplexity_eq (word : Nat → Fin 4) (n : Nat) :
    RigoStipulantiWhitelandC.factorComplexity word n =
      ThueMorseFactorRigidity.factorComplexity word n := by
  unfold RigoStipulantiWhitelandC.factorComplexity ThueMorseFactorRigidity.factorComplexity
  exact congrArg Finset.card (wordFactorSet_eq word n)

end RigoStipulantiWhitelandC

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro ell hell
  have upstream := ThueMorseFactorRigidity.result
  unfold ThueMorseFactorRigidity.claim at upstream
  obtain ⟨word, hierarchy⟩ := upstream ell hell
  refine ⟨word, ?_⟩
  simpa only [ThueMorseFactorRigidity.Hierarchy, ThueMorseFactorRigidity.Unbounded,
    ThueMorseFactorRigidity.Prec, RigoStipulantiWhitelandC.binomialAt_eq,
    RigoStipulantiWhitelandC.factorComplexity_eq] using hierarchy
