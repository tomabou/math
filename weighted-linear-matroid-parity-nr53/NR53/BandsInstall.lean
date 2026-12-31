import NR53.BandsTree

/-! The actual selection policy retains the broad child's pin whenever it can. A change without a new row can only go from row to column. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}

variable [Fintype U] {E : R.Resolution} {t : ℕ}
namespace Forest
variable (b : Forest R h γ) (g : Guide E) (x : Data F) (m : g.Heads)
variable {m₀ : ℕ} (st : Sticky g m₀) (ind : ∀ i, γ i = true ↔ i.val < m₀)
  (mat : Graded D.B γ Bool.not) (src : ∃ b, MonoRow γ b D.c) (cl : R.NoInside D.B)
include b

include st ind mat src cl in
theorem save (l : g.stage.level m.val = 2) (e : ¬Save.Fused g m)
    (d : binary γ {i | g.toHead i = m}) :
    Tree γ (Save.record g x h t) {i | g.toHead i = m} m.val := by
  have y (i) (r : g.toHead i = m) : Save.record g x h t i =
      Pile.add (h i) t (Wedge.home R i).val (g.coeff i) x i.val := by
    rw [Save.record,r,ite_eq_right e,Save.update,Save.stage_at g m _ r,ite_eq_left l]
  have cells (j i) : i ∈ childAt (Save.record g x h t) {i | g.toHead i = m} j ↔
      g.toHead i = m ∧ Wedge.home R i = j := by
    refine and_congr_right fun w => ?_
    rw [y i w,Pile.top_add,Fin.val_inj]
  have group (j) (r : (childAt (Save.record g x h t) {i | g.toHead i = m} j).Nonempty) :
      R.hub (R.ofAxis j) = j ∧ E.together (R.ofAxis m.val) (R.ofAxis j) ∧
        childAt (Save.record g x h t) {i | g.toHead i = m} j = {k | R.ofAxis k = R.ofAxis j} := by
    obtain ⟨i,y⟩ := r
    obtain ⟨a,u⟩ := (cells j i).mp y
    subst j
    unfold Wedge.home
    rw [R.own]
    refine ⟨rfl,Guide.into.mp a,?_⟩
    ext k
    rw [cells]
    unfold Wedge.home
    have eq : R.hub (R.ofAxis k) = R.hub (R.ofAxis i) ↔ R.ofAxis k = R.ofAxis i :=
      ⟨fun z => by simpa only [R.own] using congrArg R.ofAxis z,congrArg R.hub⟩
    rw [eq]
    exact and_iff_right_of_imp (fun d => (Subtype.ext (g.together d)).trans a)
  refine .more (g.held m) d (fun i r => by rw [y i r];exact Nat.succ_pos _)
    (fun i r => by rw [y i r,Pile.top_add];exact (Wedge.home R i).isLt) ?_ ?_
  · intro j r
    obtain ⟨a,_,p⟩ := group j r
    have u := b (R.ofAxis j)
    rw [a,← p] at u
    apply u.change
    intro k f
    right
    rw [lower,y k ((cells j k).mp f).1]
    exact Pile.previous ..
  · intro j w old
    obtain ⟨u,v,r,s,a,b',d⟩ := w
    obtain ⟨p,l₁,l₂⟩ := group j ⟨u,r⟩
    rw [l₂] at r s old
    have big : R.Broad (R.ofAxis j) :=
      ⟨u,v,r,s,a.trans_eq p.symm,b'.trans_eq p.symm,d⟩
    have rr := st.retain (a₀:=m) b.exactSize.slim ind mat src cl
      ((g.hot _).mp l) l₁ big (fun i y e => old i (Guide.into.mpr y) e)
    rw [p] at rr
    exact rr.imp Eq.symm id

theorem no_save (e : ¬(g.stage.level m.val = 2 ∧ ¬Save.Fused g m)) :
    Tree γ (Save.record g x h t) {i | g.toHead i = m} m.val := by
  have p : {i | g.toHead i = m} = {i | R.ofAxis i = R.ofAxis m.val} := by
    ext i
    have y : Wedge.home R m.val = m.val := (Recording.steady g m e _).mpr (g.held m)
    change g.toHead i = m ↔ R.ofAxis i = R.ofAxis m.val
    rw [← home_iff,y,Recording.steady g m e]
  have u := b (R.ofAxis m.val)
  have a₀ : R.hub (R.ofAxis m.val) = m.val :=
    (Recording.steady g m e _).mpr (g.held m)
  rw [← p,a₀] at u
  apply u.change
  intro i l
  left
  rw [Save.record,show g.toHead i = m from l]
  split
  · rfl
  next d =>
    rw [Save.update,Save.stage_at g m _ l,ite_eq_right (fun r => e ⟨r,d⟩)]
    split <;> rfl

include st ind mat src cl in
theorem keep (a : Graded D.B γ Bool.not) {M : Matrix (Fin n) (Fin n) F} (w : Alt M)
    (v : Fin n → F) : Forest (g.clusters M v w) (Save.record g x h t) γ := by
  intro k
  by_cases z : g.stage.level k.val = 2 ∧ ¬Save.Fused g k
  · exact b.save g x k st ind mat src cl z.1 z.2 (b.exactSize.slim.next g a v w k)
  exact b.no_save g x k z

end Forest

end NR53.Phys.Bands
