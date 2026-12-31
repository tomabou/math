import NR53.Ties
import NR53.Setup

/-! Removing the unit columns from the basis test. There is no assumption
about the rank of the underlying array. -/
set_option autoImplicit false
namespace NR53
open Module Finset Matrix
variable {F : Type} [Field F] {r p : ℕ} {J : Selection p} {S : Selection r}
  {A : Mat F r p}

theorem completed_empty (A : Mat F r p) : Completed A ∅ univ :=
  (full_iff.mp (all_links A)).1

theorem full_iff_pairs : Completed A J ∅ ↔ CompletePairs A J := by
  constructor
  · intro h
    exact ⟨h.free,by simpa using h.2⟩
  · intro h
    obtain ⟨S,y⟩ := h.1.complete
    have : S.card = 0 := by have := h.2; have := y.2; omega
    exact card_eq_zero.mp this ▸ y

noncomputable def singleColumn (F : Type) [Field F] {r : ℕ} (S : Selection r)
    (i : ↥S) : Fin r → F := Pi.basisFun F (Fin r) i.val

theorem unit_component (S : Selection r) (g : Fin r → F) (x : Fin r) :
    (∑ i : ↥S, g i.val • singleColumn F S i) x = if x ∈ S then g x else 0 := by
  rw [Finset.sum_apply]
  change (∑ i : ↥S, g i.val * (Pi.basisFun F (Fin r) i.val x)) = _
  rw [sum_coe_sort S (fun j => g j * (Pi.basisFun F (Fin r) j x))]
  simp [Pi.single_apply,mul_ite]

theorem augment_independent {I : Type} [Fintype I] {v : I → Fin r → F}
    {E : Type} {u : E → Fin r} (cover : ∀ x, x ∉ S ↔ ∃ i, u i = x) :
    LinearIndependent F (Sum.elim v (singleColumn F S)) ↔
    LinearIndependent F (fun j i => v j (u i)) := by
  constructor
  · rw [Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
    intro h g hg
    let t := ∑ j, g j • v j
    have small (i : E) : t (u i) = 0 := by
      have z := congrFun hg i
      rw [Finset.sum_apply] at z
      unfold t
      rw [Finset.sum_apply]
      exact z
    have eq : ∑ j, Sum.elim g (fun i : ↥S => -t i.val) j •
        Sum.elim v (singleColumn F S) j = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl,Sum.elim_inr]
      funext x
      change t x + (∑ i : ↥S, -t i.val • singleColumn F S i) x = 0
      rw [unit_component S (fun j => -t j)]
      by_cases hx : x ∈ S
      · simp [hx]
      · obtain ⟨i,rfl⟩ := (cover x).mp hx
        simp [hx,small]
    exact fun i => h _ eq (Sum.inl i)
  · intro h
    let f : (Fin r → F) →ₗ[F] (E → F) := LinearMap.funLeft F F u
    have hx : LinearIndependent F (singleColumn F S) :=
      (Pi.basisFun F (Fin r)).linearIndependent.comp _ Subtype.val_injective
    have kill (j : ↥S) : f (singleColumn F S j) = 0 := by
      funext i
      have hi : u i ∉ S := (cover _).mpr ⟨i,rfl⟩
      have ne : u i ≠ j.val := by rintro eq; exact hi (eq.symm ▸ j.property)
      change Pi.basisFun F (Fin r) j.val (u i) = 0
      simp [ne]
    have a := Blocks.combine (x := singleColumn F S) (y := v) f hx kill h
    have eq : Sum.elim (singleColumn F S) v ∘ Equiv.sumComm I ↥S =
        Sum.elim v (singleColumn F S) := by funext i; cases i <;> rfl
    rw [← eq,linearIndependent_equiv]
    exact a

theorem projected_iff {E : Type} {u : E → Fin r} (cover : ∀ x, x ∉ S ↔ ∃ i, u i = x) :
    Completed A J S ↔
    LinearIndependent F (fun (j : ↥J × Bool) (i : E) => A (u i) (j.1.val,j.2)) ∧
      2*J.card + S.card = r :=
  and_congr (augment_independent (v := (selected A J).col) cover) Iff.rfl

def minor2 (A : Mat F r p) (i : Fin p) (x y : Fin r) :=
  A x (i,false)*A y (i,true) - A x (i,true)*A y (i,false)

theorem pair_regular {x y : Fin r} {j : Fin p} (sep : univ \ S = {x,y})
    (h : Completed A {j} S) : minor2 A j x y ≠ 0 := by
  let u : Fin 2 → Fin r := ![x,y]
  let f := fun i : Fin 2 => ((⟨j,mem_singleton_self j⟩ : ↥({j} : Selection p)),i == 1)
  have inj : Function.Injective f := by
    intro i k h
    have := congrArg Prod.snd h
    fin_cases i <;> fin_cases k <;> simp [f] at *
  have c (z : Fin r) : z ∉ S ↔ ∃ i, u i = z := by
    have h : z ∉ S ↔ z ∈ univ \ S := by simp
    rw [h,sep,mem_insert,mem_singleton]
    exact ⟨fun h => h.elim (fun h => ⟨0,h.symm⟩) (fun h => ⟨1,h.symm⟩),
      by rintro ⟨i,rfl⟩; fin_cases i <;> simp [u]⟩
  let B : Matrix (Fin 2) (Fin 2) F := of fun i k => A (u i) (j,k == 1)
  have li : LinearIndependent F B.col := ((projected_iff c).mp h).1.comp _ inj
  have ne := ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp li)).ne_zero
  rw [det_fin_two] at ne
  exact ne

end NR53
