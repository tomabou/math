import NR53.Stacked

/-! Only the head of a shrinking part can trigger a release.
All other positions use the entire remaining time as their bound. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)

section

include w

theorem wide (i : Fin n) : wideAt (contact x) (Fin.val i) = true ↔ w.guide.stage.level i = 2 :=
  (w.view.full i).trans (w.guide.hot i).symm

theorem limit_at (i : Fin n) : due (armed x) (contact x) i.val =
    if w.guide.stage.level i = 1 ∧ w.guide.stage.pin i = i
      then limitOf (leftTime x) (piles n x i) else leftTime x := by
  simp only [due,w.wide,w.view.speed,w.guide.speed,w.state.limit]
  change (if _ then leftTime x else if _ then _ else leftTime x) = _
  have u := w.guide.stage.max i
  split_ifs <;> first | rfl | omega | grind

theorem safe_at (b : w.guide.Heads)
    (v : w.guide.stage.level b.val = 1) (n' : 0 < (piles n x b.val).1) :
    elapsed x ≤ (piles n x b.val).1 := by
  have a := w.safe.1 b.val
  change elapsed x ≤ due (armed x) (contact x) b.val.val at a
  rwa [w.limit_at,ite_eq_left ⟨v,b.property⟩,limitOf,ite_eq_right n'.ne'] at a

theorem trigger (l : elapsed x < leftTime x) (i : Fin n)
    (e : elapsed x = due (armed x) (contact x) i.val) :
    w.opening (w.parts.ofAxis i) := by
  rw [w.limit_at,limitOf] at e
  split at e
  next v =>
    change w.guide.stage.level (w.guide.stage.pin i) = 1 ∧
      endsAt (piles n x (w.guide.stage.pin i)) (elapsed x)
    rw [v.2]
    exact ⟨v.1,by split at e <;> omega,by split at e <;> omega⟩
  · omega

theorem ready (b : w.guide.Heads) :
    Rim (paint n (climb x).1.1) (evalAt n (climb x).1.1.1.2) w.stored b.val
      {i | w.guide.toHead i = b} (w.present b) (w.opening b) := by
  rw [w.priced]
  exact Save.kept_rim w.guide b D.form (P := P) (s := paint n x.1.1) (h := piles n x)
    w.state.saved paint_odd w.state.root.priced w.state.root.one_color
    w.state.clean x.1.1.1.1 w.state.root.data.mat w.pos (w.safe_at b)

end

/-! Interpreting the flags and the exposed stacks. The choices
below are proof witnesses. The machine reads only array entries. -/
section

include w

theorem written (i : Fin n) :
    (climb x).2 i.val = install (blocked x.1.1.1.1 (contact x)) x.1.1.1.1
      (contact x) (elapsed x) i.val (piles n x i) := by
  simp only [climb,shiftAll,w.state.root.data.length,tab_in _ _ i.isLt];rfl

theorem pin (i : Fin n) :
    pinAt x.1.1.1.1 (contact x) i.val = (w.guide.stage.pin i).val := by
  have y := w.state.root.pin w.view i
  simp only [nextData,w.state.root.data.length,tab_in _ _ i.isLt] at y
  exact y

theorem avoid (b : w.guide.Heads) :
    blocked x.1.1.1.1 (contact x) b.val.val ≠ true ↔
      ∀ i, w.guide.toHead i = b → Wedge.home (startHubs R x.1.1) i = b.val ∧ w.guide.coeff i = 0 := by
  rw [ne_eq,blocked,scatter_at,w.state.root.data.length]
  constructor
  · intro y i h
    by_contra z
    apply y
    refine ⟨i.val,i.isLt,?_⟩
    have e : w.guide.stage.pin i = b.val := congrArg Subtype.val h
    rw [badMark,w.pin,w.view.value,w.state.root.data.hub,e,ite_eq_right]
    exact fun q => z ⟨Fin.ext q.1,q.2⟩
  · rintro y ⟨i,l,e⟩
    let k : Fin n := ⟨i,l⟩
    change badMark _ _ k.val = _ at e
    rw [badMark,w.pin,w.view.value,w.state.root.data.hub,w.state.root.data.length] at e
    split at e
    · exact b.val.isLt.ne e.symm
    next z =>
      obtain ⟨m,q⟩ := y k (Subtype.ext (Fin.ext e))
      exact z ⟨(congrArg Fin.val m).trans e.symm,q⟩

theorem flagged (i : Fin n) :
    ((climb x).2 i.val).1 = true ↔ w.guide.stage.level i = 1 ∧ endsAt (piles n x i) (elapsed x) := by
  rw [w.written,install]
  have l := w.guide.stage.max i
  simp only [w.wide,w.view.speed,w.guide.speed,endsAt]
  split_ifs <;> simp <;> grind

theorem pushed (i : Fin n) : ((climb x).2 i.val).2 = w.stored i := by
  rw [w.written,install,stored,Save.record,Save.Fused,← w.avoid]
  have l := w.guide.stage.max i
  simp only [Guide.toHead,w.guide.stage.common,w.wide,w.view.speed,w.guide.speed,w.pin,
    w.view.value,w.state.root.data.hub,Save.update]
  split_ifs <;> first | rfl | omega | grind

theorem flags (i : Fin n) :
    ((climb x).2 i.val).1 = true ↔ w.opening (w.parts.ofAxis i) := by
  rw [w.flagged]
  change _ ↔ w.guide.stage.level (w.guide.stage.pin i) = 1 ∧
    endsAt (piles n x (w.guide.stage.pin i)) (elapsed x)
  rw [w.guide.stage.common]
  apply and_congr_right
  intro v
  have y := mt (w.guide.hot i).mpr (by omega)
  have e : w.guide.stage.pin i = R.hub (R.ofAxis i) := ite_eq_right y
  rw [e,endsAt,endsAt,(w.state.saved _).size i rfl]

def peel : Peel w.parts (paint n (climb x).1.1) (evalAt n (climb x).1.1.1.2)
    w.stored w.present w.opening :=
  let e := panels (R := w.parts) (P := w.present) (o := w.opening) paint_odd w.ready
  ⟨e.choose,e.choose_spec⟩

theorem registered : Registered (climb x) w.peel := ⟨w.mid,w.flags,w.pushed⟩

theorem next : Stacked w.peel.hubs (hopBack x) w.peel.parts :=
  ⟨w.registered.root_next,fun _ _ e =>
    w.peel.clean (w.guide.clean D.form D.c) _ _ (congrArg Subtype.val e),w.registered.next_loaded⟩

theorem trial (k : ℕ) (e : k < x.1.2.1) :
    trialRow n (hopBack x).1 k =
      w.peel.ray (w.guide.pullRow (trialRow n x.1 k)) := by
  rw [hopBack,w.registered.trial k e]
  exact congrArg w.peel.ray (w.state.root.updated w.view x.1.2.2 k _ e)

end

/-! One entirely executable step, including arbitrarily many
simultaneous openings. No positivity hypothesis on a trial is used. -/
section

include w

theorem reveals : Reveals w.guide.stage (startHubs w.parts (climb x).1.1)
    (startHubs w.peel.hubs (climb x).1.1) w.peel.boss w.opening :=
  w.peel.revealed (fun _ => rfl) (fun _ a => a.1)

theorem release : Release (startHubs w.parts (climb x).1.1) w.guide.sign
    (Opening.pieces (w.peel.tight w.mid) w.peel.boss) := by
  apply w.peel.release w.mid w.reveals
  intro k a i e
  have b : w.guide.stage.pin i = k.val := congrArg Subtype.val e
  have y : w.guide.stage.level i = 1 := (Save.stage_at w.guide k i e).trans a.1
  change -w.guide.velocity i = if k.val = i then 1 else -1
  rw [w.guide.speed,b,y]
  by_cases h : k.val = i <;> simp [h]

theorem arrives : Arrives w.reveals.children (startHubs w.peel.hubs (hopBack x).1.1) :=
  w.reveals.arrives (w.peel.tight w.mid) w.endTime (w.peel.input w.mid)
    (w.peel.kept w.mid) w.release

theorem equal_fees (v : Fin n → F) :
    fees w.peel.hubs w.peel.parts (w.peel.ray (w.guide.pullRow v)) = fees R P v := by
  rw [w.peel.fees]
  exact Save.kept_fees w.guide D.form (P := P) (s := paint n x.1.1)
    (p := evalAt n x.1.1.1.2) (h := piles n x) w.state.saved paint_odd w.state.clean D.c v

theorem quote_at {v : Fin n → F} {a : ℤ} (d : quote x.1.1 v a) :
    ∃ b, quote (hopBack x).1.1 (w.peel.ray (w.guide.pullRow v)) b ∧
      Jump (fees R P v) (elapsed x) a b := by
  have m := w.peel.exact_forms w.mid
  have l := w.peel.shear
  have y : Shape (startHubs w.peel.hubs (climb x).1.1)
      (evalAt n (climb x).1.1.1.2) (paint n (climb x).1.1) w.peel.parts :=
    ⟨(w.peel.loaded.shape paint_odd).real,(w.peel.loaded.shape paint_odd).place⟩
  conv at m => arg 1; rw [w.priced]
  conv at l => arg 1; rw [w.priced]
  conv at y => arg 2; rw [w.priced]
  obtain ⟨r,e,g⟩ := w.endTime.opened_jump w.safe (w.peel.tight w.mid) w.peel.split
    w.reveals.parent w.release m l paint_odd y d
  refine ⟨r,?_,?_⟩
  · change Bid (evalAt n (climb x).1.1.1.2) _ _ _
    conv => arg 1; rw [w.priced]
    exact e
  · rw [← w.equal_fees v]
    exact g

end

end Look

end NR53.Front
