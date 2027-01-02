import NR53.TakeUnits
import NR53.RootAnswer

/-! Build the explicit root matrix with two selector slots per
potential pivot. Unused pivot slots are immaterial. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Matrix Finset Skew Skew.Hubs Wedge Fan Rack
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {g : Fin n → Prop}
  {i j : Fin n} {Z : Finset (Fin n)}
  {m : Fin n → Fin n} {x : Data F}

def realAt (x : Data F) (i : ℕ) := decide (x.2.2.2 (x.2.1 i) = 0)
def looseAt (x : Data F) (i : ℕ) := (!realAt x i) && !(decide (x.2.1 i = i))

namespace EndGraph
variable (v : EndGraph R x g m)
include v

omit [Fintype U] in
theorem real (i : Fin n) : realAt x i.val = true ↔ R.ofAxis i ∈ others R g := by
  simp only [realAt,v.view.hub,v.view.input,decide_eq_true_eq]
  exact ⟨fun h t => one_ne_zero ((v.gates.onGate _ t).symm.trans h),v.gates.offGate _⟩

omit [Fintype U] in
theorem loose (i : Fin n) : looseAt x i.val = true ↔ ∃ j, g j ∧ m j = i := by
  simp only [looseAt,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,v.real,
    decide_eq_true_eq,v.view.hub,Fin.val_inj]
  constructor
  · rintro ⟨h,e⟩
    have u : g (R.hub (R.ofAxis i)) := by
      by_contra a
      exact h a
    obtain ⟨k,rfl⟩ := (R.cover i).resolve_left (Ne.symm e)
    exact ⟨_,u,((v.single _ u).only k (R.own _).symm).symm⟩
  · rintro ⟨j,h,rfl⟩
    have q := (v.single _ h).mate
    rw [q.1]
    exact ⟨fun z => z (by rwa [v.head _ h]),Ne.symm q.2⟩

end EndGraph
end NR53.Front
