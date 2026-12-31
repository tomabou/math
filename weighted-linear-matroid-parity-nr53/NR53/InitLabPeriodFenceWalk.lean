import NR53.InitLabPeriodFence
import NR53.InitLabPeriodNumerical

/-! A new saved frame is above every protected level carried by its children. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Matrix Module Skew Skew.Hubs Front Wedge Phys Phys.Bands
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}
variable [Fintype U] [DecidableEq F] {x y : Cabinet F}
variable {μ ρ : Fin n → ℕ} {σ : Fin n → Set (Fin n) → Prop}
open scoped Classical

section
variable {E : R.Resolution} {t : ℕ}
namespace Protected
variable (b : Protected R h μ σ) (g : Guide E) (x : Front.Data F) (m : g.Heads)

include b

theorem save (l : g.stage.level m.val = 2) (e : ¬Save.Fused g m) :
    Fenced μ σ (Save.record g x h t) {i | g.toHead i = m} m.val := by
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
  refine .more ?_ ?_
  · intro i r
    rw [y i r]
    exact Nat.lt_succ_of_le ((b (R.ofAxis i)).sealed rfl)
  intro j r
  obtain ⟨a,_,p⟩ := group j r
  have u := b (R.ofAxis j)
  rw [a,← p] at u
  apply u.change
  intro k f
  right
  rw [lower,y k ((cells j k).mp f).1]
  exact Pile.previous ..

theorem no_save (e : ¬(g.stage.level m.val = 2 ∧ ¬Save.Fused g m)) :
    Fenced μ σ (Save.record g x h t) {i | g.toHead i = m} m.val := by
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

theorem keep {M : Matrix (Fin n) (Fin n) F} (w : Alt M)
    (v : Fin n → F) : Protected (g.clusters M v w) (Save.record g x h t) μ σ := by
  intro k
  by_cases z : g.stage.level k.val = 2 ∧ ¬Save.Fused g k
  · exact b.save g x k z.1 z.2
  exact b.no_save g x k z

end Protected
end

/-! A popped branch can only expose children if it was strictly above their protected levels. -/
section
variable (b : Protected R h μ σ) (z : Peel R s p h P o)

include b

theorem Protected.release (w₀ : ∀ i, μ i ≤ (z.pile i).2.1) : Protected z.hubs z.pile μ σ := by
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
    have y : Fenced μ σ (lower h) (childAt h V k.val) k.val := by
      cases b a with
      | more _ t => exact t _ v
      | stop t =>
        have f := w₀ k.val
        rw [Peel.pile,ite_eq_left l] at f
        change μ k.val ≤ (h k.val).2.1 - 1 at f
        have d := t k.val rfl
        have p := g.exists_at k.val rfl
        omega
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

/-! The protected sets survive a whole numerical movement. -/
def Sheltered (μ : Fin n → ℕ) (σ : Fin n → Set (Fin n) → Prop) (x : Cabinet F) :=
  ∀ i : Fin n, Fenced μ σ (piles n x)
    {j | currentPin n x j = currentPin n x i} (currentPin n x i)

theorem sheltered_iff (a : InputOK R x.1.1.1.1) :
    Sheltered μ σ x ↔ Protected R (piles n x) μ σ := by
  have e (i : Fin n) : {j | currentPin n x j = currentPin n x i} =
      {j | R.ofAxis j = R.ofAxis i} := by
    ext j
    rw [(printed a).1]
    exact home_iff R j i
  simp only [Sheltered,e]
  rw [(printed a).1]
  unfold Wedge.home
  exact ⟨fun v k => by simpa only [R.own] using v (R.hub k),fun v i => v _⟩

theorem Sheltered.hop (b : Sheltered μ σ x) (w : Look R x P)
    (a : ∀ i : Fin n, μ i ≤ ((hopBack x).2 i.val).2.1) : Sheltered μ σ (hopBack x) := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
  have d := w.state.root.data
  have v : Protected (startHubs R x.1.1) (piles n x) μ σ := (sheltered_iff d).mp b
  have q : Protected w.parts w.stored μ σ := v.keep w.guide x.1.1.1.1 D.form D.c
  apply (sheltered_iff w.next.root.data).mpr
  change ∀ i : Fin n, μ i ≤ (piles n (hopBack x) i).2.1 at a
  rw [StepView.newpile w] at a ⊢
  exact q.release w.peel a

theorem Sheltered.walk {d t : ℕ} (b : Sheltered μ σ x)
    (v : Locked d t μ ρ x) (p : 0 < d)
    (w : Front.Walk R x P y) (u : t + leftTime x < d+2) :
    Sheltered μ σ y := by
  induction w generalizing t with
  | stop => exact b
  | @step U H _ B R x y P w _ ih =>
    have g := w.le
    obtain ⟨a,_⟩ := v.next p w (by omega)
    exact ih (b.hop w (fun i => (a.time i).held)) a (by rw [Look.spent];omega)

theorem Sheltered.move [Fintype H] {z : Depot F} {l d t : ℕ}
    (b : Sheltered μ σ (start z 0))
    (v : Locked d t μ ρ (start z 0)) (p : 0 < d) (w : Stacked R (start z 0) P)
    (u : t + 2*l < d+2) :
    Sheltered μ σ (start (moved z l) 0) := by
  have h : Stacked R (start z l) P :=
    ⟨⟨w.root.data,w.root.pair,w.root.base,w.root.same⟩,w.clean,w.saved⟩
  have q : Sheltered μ σ (start z l) := b
  have t₁ := q.walk (v.copy rfl rfl) p (Front.walk h) u
  exact t₁

end NR53.Branched.Rescan.Period
