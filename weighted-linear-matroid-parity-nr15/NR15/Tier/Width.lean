import NR15.Tier.Reindex

/-! Cardinality of a live odd realization. No assumption about matrix
characteristic or equality of costs is needed. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Matrix Sum NR53.Skew
variable {F R C : Type} [Field F] [Fintype R] [Fintype C]

theorem card_of_inj (A : Matrix R C F)
    (kill : ∀ y, A *ᵥ y = 0 → y = 0) : Fintype.card C ≤ Fintype.card R := by
  have inj : Function.Injective A.mulVec := by
    intro x y e
    exact sub_eq_zero.mp (kill _ (by rw [mulVec_sub, e, sub_self]))
  have a := linearIndependent_iff_card_eq_finrank_span.mp (Matrix.mulVec_injective_iff.mp inj)
  rw [Set.finrank, ← rank_eq_finrank_span_cols] at a
  rw [a]
  exact A.rank_le_card_height

theorem card_of_inj_one (A : Matrix R C F) (p : C → F)
    (kill : ∀ y, A *ᵥ y = 0 → p ⬝ᵥ y = 0 → y = 0) :
    Fintype.card C ≤ Fintype.card R + 1 := by
  let N := Matrix.of (fun i : Option R => Option.elim i p (fun j => A j))
  rw [← Fintype.card_option]
  apply card_of_inj N
  intro y h
  exact kill _ (funext fun i => congrFun h (some i)) (congrFun h none)

theorem Response.width {A : Matrix R C F} {v : R ⊕ C → F}
    (h : Response F (nullspace (bipartite A)) v) (n : v ≠ 0) :
    Fintype.card C ≤ Fintype.card R + 1 ∧ Fintype.card R ≤ Fintype.card C + 1 := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp n
  let p : R ⊕ C → F := Pi.single i (1 : F)
  have r : Regular (border (bipartite A) p) :=
    (h.test (bipartite_alt A) p).mpr (by simpa [p] using hi)
  have d : p = Sum.elim (p ∘ inl) (p ∘ inr) := by ext j; cases j <;> rfl
  constructor
  · apply card_of_inj_one A (p ∘ inr)
    intro y hy py
    have e : bipartite A *ᵥ Sum.elim 0 y = 0 := by
      rw [bipartite_iff]
      exact ⟨hy,mulVec_zero _⟩
    have a : p ⬝ᵥ Sum.elim 0 y = 0 := by
      rw [d,sumElim_dotProduct_sumElim,dotProduct_zero,zero_add]
      exact py
    exact funext (fun j => congrFun (r.border_kernel e a) (inr j))
  · apply card_of_inj_one Aᵀ (p ∘ inl)
    intro y hy py
    have e : bipartite A *ᵥ Sum.elim y 0 = 0 := by
      rw [bipartite_iff]
      exact ⟨mulVec_zero _,hy⟩
    have a : p ⬝ᵥ Sum.elim y 0 = 0 := by
      rw [d,sumElim_dotProduct_sumElim,dotProduct_zero,add_zero]
      exact py
    exact funext (fun j => congrFun (r.border_kernel e a) (inl j))

namespace Builder
open Ordinary NR53
variable {x : Input F} (T : Selection (even x).pairs)
  [Fintype (oldSet T)] [Fintype (Legs T)]

omit [Fintype ↑(oldSet T)] [Fintype (Legs T)] in
theorem size_of_cols [Fintype (Sel (oldSet T) False (Legs T))] :
    Fintype.card (Sel (oldSet T) False (Legs T)) = 2*T.card := by
  rw [Fintype.card_congr (Equiv.ofBijective _ (column_bij T)), Fintype.card_prod]
  simp [mul_comm]

theorem size_augmented (q : Prop) [Decidable q] :
    Fintype.card (Sel (oldSet T) q (Legs T)) = 2*T.card + (if q then 2 else 0) := by
  classical
  have h := size_of_cols T
  simp [Sel] at h
  by_cases p : q <;> simp [Sel, p] <;> omega

theorem size_live (q : Prop) [Decidable q] [ft : Fintype (Sel (oldSet T) q (Legs T))]
    {A : Matrix (Rows (B x)) (Sel (oldSet T) q (Legs T)) F}
    {v : Rows (B x) ⊕ Sel (oldSet T) q (Legs T) → F}
    (h : Response F (nullspace (bipartite A)) v) (n : v ≠ 0) :
    T.card + (if q then 1 else 0) = black x ∨
      T.card + (if q then 1 else 0) = black x + 1 := by
  have ⟨a,b⟩ := h.width n
  have m := size_augmented T q
  have k : Fintype.card (Sel (oldSet T) q (Legs T)) =
      2*T.card + (if q then 2 else 0) := by
    convert m using 1
    congr 1 <;> exact Subsingleton.elim _ _
  have e : Fintype.card (Rows (B x)) = 2*black x + 1 := by
    rw [row_count, Fintype.card_fin]
  split_ifs at k ⊢ <;> omega

end Builder
end NR15.Tier
