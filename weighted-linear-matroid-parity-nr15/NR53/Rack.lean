import NR53.RootBest

/-! The first k ordinary pairs are baseline unit columns, followed
on the row side by the original singletons. -/
set_option autoImplicit false
namespace NR53.Rack
open Matrix Finset Module Ordinary Skew
variable {F : Type} [Field F] {r p k : ℕ}

def givenPairs (p k : ℕ) : Selection p := univ.filter (fun i => i.val < k)
def loose (r k : ℕ) : Selection r := univ.filter (fun i => 2*k ≤ i.val)

@[simp] theorem given {i : Fin p} : i ∈ givenPairs p k ↔ i.val < k := by simp [givenPairs]
@[simp] theorem single {i : Fin r} : i ∈ loose r k ↔ 2*k ≤ i.val := by simp [loose]

structure Sized (r p k : ℕ) : Prop where
  cols : k ≤ p
  rows : 2*k ≤ r

namespace Sized
variable (w : Sized r p k)

def atRow : LocalAxes (givenPairs p k) (loose r k) → Fin r
  | .inl (i,b) => ⟨2*i.val.val + leg b,by
      have := given.mp i.property
      have := w.rows
      cases b <;> simp [leg] <;> omega⟩
  | .inr i => i.val

theorem inject : Function.Injective w.atRow := by
  rintro (⟨i,b⟩|i) (⟨j,c⟩|j) h
  · have e := congrArg Fin.val h
    have q : i.val.val = j.val.val ∧ b = c := by
      cases b <;> cases c <;> simp [atRow,leg] at e ⊢ <;> omega
    rw [Subtype.ext (Fin.ext q.1),q.2]
  · have := given.mp i.2; have := single.mp j.2
    have e := congrArg Fin.val h
    cases b <;> simp [atRow,leg] at e <;> omega
  · have := single.mp i.2; have := given.mp j.2
    have e := congrArg Fin.val h
    cases c <;> simp [atRow,leg] at e <;> omega
  · exact congrArg Sum.inr (Subtype.ext h)

theorem onto : Function.Surjective w.atRow := by
  intro i
  by_cases e : 2*k ≤ i.val
  · exact ⟨.inr ⟨i,single.mpr e⟩,rfl⟩
  let j : Fin p := ⟨i.val/2,by have := w.cols; omega⟩
  have h : j ∈ givenPairs p k := given.mpr (by dsimp [j]; omega)
  exact ⟨.inl (⟨j,h⟩,decide (i.val%2 = 1)),Fin.ext (by
    simp [atRow,leg,j]; split <;> omega)⟩

noncomputable def arrangement : LocalAxes (givenPairs p k) (loose r k) ≃ Fin r :=
  Equiv.ofBijective w.atRow ⟨w.inject,w.onto⟩

include w in
theorem tall : 2*(givenPairs p k).card + (loose r k).card = r := by
  have e := Fintype.card_congr w.arrangement
  rwa [local_axes_card,Fintype.card_fin] at e

theorem base_one {M : Mat F r p}
    (u : ∀ (j : Fin p), j.val < k → ∀ (b : Bool) (i : Fin r),
      M i (j,b) = if i.val = 2*j.val + leg b then 1 else 0) :
    base M w.arrangement = 1 := by
  ext i j
  obtain ⟨l,rfl⟩ := w.arrangement.surjective j
  rw [base,of_apply,Ordinary.old,Function.comp_apply,Equiv.symm_apply_apply,one_apply]
  rcases l with ⟨j,b⟩|j
  · change M i (j.val,b) = _
    rw [u _ (given.mp j.property)]
    simp only [← Fin.val_inj]
    rfl
  · change Pi.basisFun F (Fin r) j.val i = if i = j.val then 1 else 0
    simp [Pi.basisFun_apply,Pi.single_apply]

theorem completed {M : Mat F r p} (u : base M w.arrangement = 1) :
    Completed M (givenPairs p k) (loose r k) := by
  refine ⟨?_,w.tall⟩
  rw [ground_ids]
  have s : LinearIndependent F (base M w.arrangement).col :=
    linearIndependent_cols_iff_isUnit.mpr (by rw [u]; exact isUnit_one)
  have b : (base M w.arrangement).col ∘ w.arrangement = ground M ∘ ids _ _ := by
    ext i j
    change ground M (Ordinary.old w.arrangement (w.arrangement i)) j = _
    rw [Ordinary.old,Function.comp_apply,Equiv.symm_apply_apply]; rfl
  rw [← b]
  exact s.comp _ w.arrangement.injective

end Sized
end NR53.Rack
