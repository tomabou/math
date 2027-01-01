import FastLDMI.Canopy.Root

/-! # First edge and layout rules for the extracted tree -/
open Finset LDMI
namespace FastLDMI.Harvest
open Numeric Numeric.Entry
variable {V T : Type} [DecidableEq V] {R : Tree T V} {r x y e : V}

namespace Form
variable (f : Form R r)
include f

theorem towards_root (a : x ∈ R.edges) :
    ∃! e, e ∈ R.edges ∧ R.touches x e ∧ R.split e x r := by
  refine ⟨x,⟨a,Or.inr (f.target _ a),f.different a⟩,?_⟩
  rintro e ⟨b,u,v⟩
  rcases u with u|u
  · subst x
    exact (v (f.constant b (f.source _ b) (by rw [f.level b]; omega))).elim
  exact (f.target _ b).symm.trans u

theorem towards_child (a : y ∈ R.edges) :
    ∃! e, e ∈ R.edges ∧ R.touches (R.src y) e ∧ R.split e (R.src y) y := by
  have q (e : V) (b : e ∈ R.edges) : R.split e (R.src y) y ↔ e = y := by
    simpa only [f.target _ a] using f.cuts a b
  exact ⟨y,⟨a,Or.inl rfl,(q _ a).mpr rfl⟩,fun _ h => (q _ h.1).mp h.2.2⟩

theorem route (a : x ∈ R.verts) (b : y ∈ R.verts) (n : x ≠ y) :
    ∃! e, e ∈ R.edges ∧ R.touches x e ∧ R.split e x y := by
  induction h : (path R y).card using Nat.strong_induction_on generalizing y with
  | h m ih =>
    by_cases v : y = r
    · subst y
      exact f.towards_root (f.branch a n)
    have u := f.branch b v
    by_cases c : x = R.src y
    · subst x; exact f.towards_child u
    have l := f.level u
    obtain ⟨z,⟨z₁,z₂,z₃⟩,p⟩ := ih _ (by omega) (f.source _ u) c rfl
    have eq (e : V) (b : e ∈ R.edges) (g : R.touches x e) :
        R.split e x y ↔ R.split e x (R.src y) := by
      have t : e ≠ y := by
        rintro rfl
        rcases g with w|w
        · exact c w.symm
        exact n (w.symm.trans (f.target _ u))
      rw [Tree.split,f.equal u b t]
    exact ⟨z,⟨z₁,z₂,(eq _ z₁ z₂).mpr z₃⟩,
      fun e q => p e ⟨q.1,q.2.1,(eq _ q.1 q.2.1).mp q.2.2⟩⟩

theorem shape (p : ∀ i, R.pos i ∈ R.verts) (t : ∀ x, R.shade x = tint R x) :
    R.Shape := by
  refine ⟨by rw [f.domain,card_insert_of_notMem f.base],f.source,?_,p,?_,
    fun _ h _ k => f.cuts k h,fun _ h _ k => f.route h k⟩
  · intro x h; rw [f.target _ h]; exact f.vertex h
  intro x h; rw [t,t]; exact f.tinted h

end Form
end FastLDMI.Harvest
