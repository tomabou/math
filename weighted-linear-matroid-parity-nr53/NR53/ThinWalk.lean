import NR53.ThinPile
import NR53.ThinRestore

/-! Keep the column bound for every descendant of a new cluster. Pushing a frame records exactly the old partition, even when the preferred pin has changed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}

section
variable [Fintype U] {E : R.Resolution} {t : ℕ}
namespace ExactSize
variable (b : ExactSize R h γ) (g : Guide E) (x : Data F) (m : g.Heads)

include b

theorem save (l : g.stage.level m.val = 2) (e : ¬Save.Fused g m)
    (d : binary γ {i | g.toHead i = m}) :
    ThinPile γ (Save.record g x h t) {i | g.toHead i = m} := by
  have y (i) (r : g.toHead i = m) : Save.record g x h t i =
      Pile.add (h i) t (Wedge.home R i).val (g.coeff i) x i.val := by
    rw [Save.record,r,ite_eq_right e,Save.update,Save.stage_at g m _ r,ite_eq_left l]
  refine .node d (fun i r => by rw [y i r];exact Nat.succ_pos _) ?_
  intro j r
  have cells (i) : i ∈ childAt (Save.record g x h t) {i | g.toHead i = m} j ↔
      g.toHead i = m ∧ Wedge.home R i = j := by
    refine and_congr_right fun w => ?_
    rw [y i w,Pile.top_add,Fin.val_inj]
  obtain ⟨i,a⟩ := r
  obtain ⟨a,u⟩ := (cells i).mp a
  have p : childAt (Save.record g x h t) {i | g.toHead i = m} j =
      {k | R.ofAxis k = R.ofAxis i} := by
    ext k
    rw [cells,← u,home_iff]
    exact and_iff_right_of_imp (fun t => (Subtype.ext (g.together t)).trans a)
  have u' := b (R.ofAxis i)
  rw [← p] at u'
  refine u'.change ?_
  intro k f
  right
  rw [y k ((cells k).mp f).1]
  exact Pile.previous ..

theorem no_save (e : ¬(g.stage.level m.val = 2 ∧ ¬Save.Fused g m)) :
    ThinPile γ (Save.record g x h t) {i | g.toHead i = m} := by
  have p : {i | g.toHead i = m} = {i | R.ofAxis i = R.ofAxis m.val} := by
    ext i
    have y : Wedge.home R m.val = m.val := (Recording.steady g m e _).mpr (g.held m)
    change g.toHead i = m ↔ R.ofAxis i = R.ofAxis m.val
    rw [← home_iff,y,Recording.steady g m e]
  have u := b (R.ofAxis m.val)
  rw [← p] at u
  apply u.change
  intro i l
  left
  rw [Save.record,show g.toHead i = m from l]
  split
  · rfl
  next d =>
    rw [Save.update,Save.stage_at g m _ l,ite_eq_right (fun r => e ⟨r,d⟩)]
    split <;> rfl

theorem keep (a : Graded D.B γ Bool.not) {M : Matrix (Fin n) (Fin n) F} (w : Alt M)
    (v : Fin n → F) : ExactSize (g.clusters M v w) (Save.record g x h t) γ := by
  intro k
  by_cases z : g.stage.level k.val = 2 ∧ ¬Save.Fused g k
  · exact b.save g x k z.1 z.2 (b.slim.next g a v w k)
  exact b.no_save g x k z

end ExactSize
end

/-! A size invariant stated entirely in the recorded arrays. It is independent of the representing family chosen in a correctness proof. -/
section
variable [Fintype U] [DecidableEq F] {x y : Cabinet F}

def LeanAt (n : ℕ) (x : Cabinet F) :=
  ∀ i : Fin n, ThinPile (side (small n x.1.1.1.1.1.2)) (piles n x)
    {j | currentPin n x j = currentPin n x i}

theorem neat (a : InputOK R x.1.1.1.1) :
    LeanAt n x ↔ ExactSize R (piles n x) (side (small n x.1.1.1.1.1.2)) := by
  have e (i : Fin n) : {j | currentPin n x j = currentPin n x i} =
      {j | R.ofAxis j = R.ofAxis i} := by
    ext j
    rw [(printed a).1]
    exact home_iff R j i
  simp only [LeanAt,e]
  exact ⟨fun v k => by simpa only [R.own] using v (R.hub k),fun v i => v _⟩

theorem LeanAt.hop (b : LeanAt n x) (w : Look R x P) : LeanAt n (hopBack x) := by
  have d := w.state.root.data
  have v : ExactSize (startHubs R x.1.1) (piles n x) (side (small n (litData x.1.1).1.2)) :=
    (neat d).mp b
  have q : ExactSize w.parts w.stored (side (small n x.1.1.1.1.1.2)) :=
    v.keep w.guide x.1.1.1.1 w.state.root.lit.color D.form D.c
  apply (neat w.next.root.data).mpr
  rw [StepView.newpile w]
  exact q.release w.peel

theorem LeanAt.walk (b : LeanAt n x) (u : Walk R x P y) : LeanAt n y := by
  induction u with
  | stop => exact b
  | step w _ ih => exact ih (b.hop w)

end

end NR53.Phys
