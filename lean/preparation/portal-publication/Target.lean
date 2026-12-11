import Mathlib

def wishpool_target_prop : Prop := (
∀ (G : Type) [AddCommGroup G] [IsAddTorsionFree G] (M N : Matroid G),
  M.Finite → N.Finite → M.Loopless → N.Loopless →
  0 < M.eRank → M.eRank = N.eRank →
  ((∀ X ⊆ N.E, X.encard + 1 = N.eRank → N.Indep X) ∧
   (∀ X ⊆ (N✶).E, X.encard + 1 = (N✶).eRank → (N✶).Indep X)) →
  M.E.ncard + 1 = N.E.ncard → (0 : G) ∉ N.E →
  ∀ k : ℕ, ∀ a : Fin k → G,
    Function.Injective a → M.IsBase (Set.range a) →
    ∃ b : Fin k → G,
      Function.Injective b ∧ N.IsBase (Set.range b) ∧
      ∀ i, a i + b i ∉ M.E
)
