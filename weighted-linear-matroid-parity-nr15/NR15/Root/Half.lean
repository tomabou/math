import NR15.DP.Order
import NR15.Root.Leaf
import NR53.Relay

/-! A terminal comparison is exactly the alternating principal test
on its output and input axes, including the two terminal axes.
All same-side output contacts are allowed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Half
open DP NR53 NR53.Skew Matrix Finset
variable {F I J : Type} [Field F] [Fintype I] [Fintype J]
  {M : Matrix (I ⊕ J) (I ⊕ J) F} {P V R : Finset ℕ} {A : Columns F} {a b : Col F}

def Inject (B : Matrix I J F) := ∀ x, B *ᵥ x = 0 → x = 0

theorem flip {B : Matrix I J F} (h : Fintype.card I = Fintype.card J)
    (u : Inject B) : Inject Bᵀ := by
  intro x hx
  apply dual_zero
  intro y
  obtain ⟨z,rfl⟩ := of_square B h u y
  rw [dotProduct_comm,← dotProduct_transpose_mulVec,hx,dotProduct_zero]

theorem regular (h : Fintype.card I = Fintype.card J)
    (alt : Alt M) (z : ∀ i j, M (.inr i) (.inr j) = 0) :
    Regular M ↔ Inject (M.submatrix Sum.inr Sum.inl) := by
  let B := M.submatrix Sum.inr Sum.inl
  have lower (x : I ⊕ J → F) (i : J) :
      (M *ᵥ x) (.inr i) = (B *ᵥ (x ∘ Sum.inl)) i := by
    simp [B,mulVec,dotProduct,Fintype.sum_sum_type,z]
  have upper (x : I ⊕ J → F) (e : ∀ i, x (.inl i) = 0) (i : I) :
      (M *ᵥ x) (.inl i) = -(Bᵀ *ᵥ (x ∘ Sum.inr)) i := by
    simp only [mulVec,dotProduct,Fintype.sum_sum_type,e,mul_zero,sum_const_zero,zero_add,
      B,transpose_apply,submatrix_apply,Function.comp_apply,← sum_neg_distrib]
    exact sum_congr rfl (fun j _ => by rw [alt.entry,neg_mul])
  constructor
  · intro reg
    have u : Inject Bᵀ := by
      intro y t
      let x := Sum.elim (fun _ : I => 0) y
      have zero : ∀ i, x (.inl i) = 0 := fun _ => rfl
      have eq : M *ᵥ x = 0 := by
        ext (i|i)
        · rw [upper x zero,show x ∘ Sum.inr = y by rfl,t]; simp
        rw [lower,show x ∘ Sum.inl = (0:I → F) by rfl,mulVec_zero]; rfl
      exact funext fun j => congrFun (reg x eq) (.inr j)
    simpa only [transpose_transpose] using flip h u
  · intro raw x hx
    have u : Inject B := raw
    have l : x ∘ Sum.inl = (0:I → F) :=
      u _ (funext fun i => by rw [←lower,hx]; rfl)
    have r : x ∘ Sum.inr = (0:J → F) := by
      apply flip h.symm u
      ext j
      have v := congrFun hx (.inl j)
      rw [upper x (fun i => congrFun l i)] at v
      simpa using v
    exact funext fun i => Sum.rec (fun i => congrFun l i) (fun j => congrFun r j) i

theorem grid_iff (P V : Finset ℕ) (A : Columns F) (a b : Col F) :
    Pair V A a b P ↔ (P \ V).card = 2 ∧ Inject (DP.grid P V A a b) := by
  constructor
  · intro h
    refine ⟨h.two,?_⟩
    intro x hx
    have u : Vanish P (DP.extend P x) := by
      apply h.inject
      · intro j hj
        rw [read_extend]
        exact congrFun hx (Sum.inl ⟨j,hj⟩)
      · rw [read_extend]
        exact congrFun hx (Sum.inr true)
      · rw [read_extend]
        exact congrFun hx (Sum.inr false)
    ext i
    rw [← extend_in x i]
    exact u i.val i.property
  · rintro ⟨t,h⟩
    refine ⟨t,?_⟩
    intro x y z s
    let u : ↥P → F := fun i => x i.val
    have read_eq (v : Col F) : DP.read P x v = ∑ i : ↥P, v i.val * u i := by
      rw [DP.read,← sum_attach]
      exact sum_congr rfl fun i _ => mul_comm _ _
    have w : DP.grid P V A a b *ᵥ u = 0 := by
      ext (j|d)
      · exact (read_eq (A j.val)).symm.trans (y _ j.property)
      cases d
      · exact (read_eq b).symm.trans s
      exact (read_eq a).symm.trans z
    exact fun i hi => congrFun (h u w) ⟨i,hi⟩

theorem pair_iff {M : Matrix (↥P ⊕ (↥(P ∩ V : Finset ℕ) ⊕ Bool))
      (↥P ⊕ (↥(P ∩ V : Finset ℕ) ⊕ Bool)) F}
    (alt : Alt M) (z : ∀ i j, M (.inr i) (.inr j) = 0)
    (cross : M.submatrix Sum.inr Sum.inl = DP.grid P V A a b) :
    Pair V A a b P ↔ (P \ V).card = 2 ∧ Regular M := by
  rw [grid_iff]
  refine and_congr_right (fun c => ?_)
  have h : Fintype.card ↥P = Fintype.card (↥(P ∩ V : Finset ℕ) ⊕ Bool) := by
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_bool,Fintype.card_coe,
      ← c,card_inter_add_card_sdiff]
  rw [regular h alt z,cross]

end NR15.Root.Half
