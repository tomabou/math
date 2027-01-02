import NR53.InitLabPeriodTier
import NR53.BandsOpen
import NR53.BandsInstall
import NR53.InitLabPeriodCards
import NR53.BandsWalk

/-! Exposing children preserves every required link. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Phys Phys.Bands Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool} {μ : Fin n → ℕ}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}

section
variable (b : RegionTrees μ R h γ) (z : Peel R s p h P o)

include b

theorem RegionTrees.release : RegionTrees μ z.hubs z.pile γ := by
  intro k
  let a := R.ofAxis k.val
  let V := {i | R.ofAxis i = a}
  have u (i) (t : z.hubs.ofAxis i = k) : i ∈ V := by
    exact (z.belongs i).symm.trans (congrArg z.boss t)
  by_cases l : o a
  · have g := ((z.valid a).popped l).points
    have m : {i | z.hubs.ofAxis i = k} = childAt h V k.val := by
      ext i
      have e (w : i ∈ V) : (Pile.top (h i)).2.1 = (z.pin i).val := by
        rw [Peel.pin,show R.ofAxis i = a from w];exact g.head i w
      constructor
      · intro t
        have y := u i t
        exact ⟨y,(e y).trans (congrArg (fun v : z.Tops => v.val.val) t)⟩
      · rintro ⟨y,t⟩
        exact Subtype.ext (Fin.ext ((e y).symm.trans t))
    have v : (childAt h V k.val).Nonempty := ⟨k.val,m ▸ z.hubs.own k⟩
    have y := (b a).down v g.exists_at
    rw [← m] at y
    apply y.change
    intro i t
    have f : R.ofAxis i = a := u i t
    rw [Peel.pile,f,ite_eq_left l];exact Or.inl rfl
  · have e : {i | z.hubs.ofAxis i = k} = V := by
      ext i
      refine ⟨u i,fun t => ?_⟩
      have w := (Released.kept z (i:=i) (by rwa [show R.ofAxis i = a from t])).1
      have y := (Released.kept z (i:=k.val) l).1
      exact Subtype.ext (w.trans ((congrArg R.hub t).trans (y.symm.trans k.property)))
    have a₀ : z.hubs.hub k = R.hub a :=
      k.property.symm.trans (Released.kept z (i:=k.val) l).1
    rw [e,a₀]
    refine (b a).change ?_
    intro i t
    exact Or.inr (Released.kept z (by rwa [show R.ofAxis i = a from t])).2.2

end

/-! The numerical selection rule gives all links of a newly installed card. -/
section
variable [Fintype U] {E : R.Resolution} {t : ℕ}
namespace RegionTrees
variable (b : RegionTrees μ R h γ) (g : Guide E) (x : Front.Data F) (m : g.Heads)
variable {m₀ : ℕ} (st : Sticky g m₀) (ind : ∀ i, γ i = true ↔ i.val < m₀)
  (mat : Graded D.B γ Bool.not) (src : ∃ b, MonoRow γ b D.c) (cl : R.NoInside D.B)

include b

include st ind mat src cl in
theorem save (l : g.stage.level m.val = 2) (e : ¬Save.Fused g m)
    (d : binary γ {i | g.toHead i = m}) :
    Tier μ γ (Save.record g x h t) {i | g.toHead i = m} m.val := by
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
  · intro j _ _ w old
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
    Tier μ γ (Save.record g x h t) {i | g.toHead i = m} m.val := by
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
    (v : Fin n → F) : RegionTrees μ (g.clusters M v w) (Save.record g x h t) γ := by
  intro k
  by_cases z : g.stage.level k.val = 2 ∧ ¬Save.Fused g k
  · exact b.save g x k st ind mat src cl z.1 z.2 (b.exactSize.slim.next g a v w k)
  exact b.no_save g x k z

end RegionTrees
end

/-! The shadow of each virtual leaf is the only omitted positive card. -/
section
variable [Fintype U] [DecidableEq F] {x y : Cabinet F}

def Arranged (n : ℕ) (z : Stock F) (x : Cabinet F) :=
  ∀ i : Fin n, Tier (fun i : Fin n => if z.virtual i.val then 1 else 0) (side (small n x.1.1.1.1.1.2)) (piles n x)
    {j | currentPin n x j = currentPin n x i} (currentPin n x i)

variable {z : Stock F}

theorem arranged_iff (a : InputOK R x.1.1.1.1) :
    Arranged n z x ↔ RegionTrees (fun i : Fin n => if z.virtual i.val then 1 else 0) R (piles n x) (side (small n x.1.1.1.1.1.2)) := by
  have e (i : Fin n) : {j | currentPin n x j = currentPin n x i} =
      {j | R.ofAxis j = R.ofAxis i} := by
    ext j
    rw [(printed a).1]
    exact home_iff R j i
  simp only [Arranged,e]
  rw [(printed a).1]
  unfold Wedge.home
  exact ⟨fun v k => by simpa only [R.own] using v (R.hub k),fun v i => v _⟩

theorem Arranged.hop (b : Arranged n z x) (w : Look R x P) : Arranged n z (hopBack x) := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
  have d := w.state.root.data
  have v : RegionTrees (fun i : Fin n => if z.virtual i.val then 1 else 0) (startHubs R x.1.1) (piles n x) (side (small n (litData x.1.1).1.2)) :=
    (arranged_iff d).mp b
  have g := w.state.root.lit
  have a : Sticky w.guide (litData x.1.1).1.2 := guided_sticky g w.view
  have l (i) : side (small n (litData x.1.1).1.2) i = true ↔ i.val < (litData x.1.1).1.2 :=
    by simp [side,small]
  have m : (startHubs R x.1.1).NoInside (Front.trimmed D x.1.1.1.2).B := by
    intro i j r
    have u := w.state.clean i j r
    simp [Front.trimmed,tightMatrix,matrix_at,u]
  have q : RegionTrees (fun i : Fin n => if z.virtual i.val then 1 else 0) w.parts w.stored (side (small n x.1.1.1.1.1.2)) :=
    v.keep w.guide x.1.1.1.1 a l g.color g.mono m g.color D.form D.c
  apply (arranged_iff w.next.root.data).mpr
  rw [StepView.newpile w]
  exact q.release w.peel

theorem Arranged.walk (b : Arranged n z x) (u : Walk R x P y) : Arranged n z y := by
  induction u with
  | stop => exact b
  | step w _ ih => exact ih (b.hop w)

theorem arranged_of_ordered (u : Bands.Ordered n x) (z : Stock F) : Arranged n z x :=
  fun i => ordered_tier (u i) _

end

end NR53.Branched.Rescan.Period
