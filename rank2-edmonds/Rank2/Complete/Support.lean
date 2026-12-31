import Rank2.Complete.Meaning

/-! Equivalent ways to read the recovered set. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Pencil
variable {n p m r : ℕ} {K : Type} [Field K] {a : Data n p m K} {s : Support m}
attribute [local irreducible] rank

structure Solution (a : Data n p m K) (r : ℕ) (s : Support m) : Prop where
  preserves : rank a s = r
  necessary : ∀ i, s i = true → rank a (Support.drop s i) < r
  first : ∀ t, rank a t = r → Support.Precedes s t
  monomial : ∃ (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin p) (d : Degree m),
    (minor a (Support.all m) I J).coeff d ≠ 0 ∧
    (∀ i, d i ≤ 2) ∧ ∀ i, d i ≠ 0 ↔ s i = true
  least_monomial : ∀ t, Witness a r t → Support.Precedes s t
  realize : ∀ (L : Type) [Field L] (f : K →+* L) (u v : L), u ≠ 0 → v ≠ 0 → u ≠ v →
    ∃ x : Fin m → L, numeric (extend f a) (Support.all m) x = r ∧
      OnMask x s ∧ ∀ i, s i = true → x i = u ∨ x i = v
  maximal : ∀ (L : Type) [Field L] (f : K →+* L) (x : Fin m → L),
    numeric (extend f a) (Support.all m) x ≤ r
  least_point : ∀ (L : Type) [Field L] (f : K →+* L) (x : Fin m → L) t, OnMask x t →
    numeric (extend f a) (Support.all m) x = r → Support.Precedes s t

theorem First.solution (hs : First a s) (he : r = rank a (Support.all m)) : Solution a r s := by
  subst r
  refine ⟨hs.1,hs.optimal.2,fun _ => hs.least,hs.optimal.witness.realized,
    fun _ => hs.least_witness,?_,?_,?_⟩
  · intro L _ f u v hu hv hn
    rw [← rank_extend f a (Support.all m)]
    exact ((first_iff_point hu hv hn).mp ((first_extend f).mpr hs)).1
  · intro L _ f x
    rw [← rank_extend f a (Support.all m)]
    exact numeric_le _ _ _
  intro L _ f x t ht hx
  rw [← rank_extend f a (Support.all m)] at hx
  exact ((first_extend f).mpr hs).least_point ht hx

end Rank2.Pencil
