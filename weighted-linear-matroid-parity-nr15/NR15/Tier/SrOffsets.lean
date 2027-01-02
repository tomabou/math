import NR15.Tier.SrScreen

/-! The two elementary updates to the unmasked panel are read from
the ordinary search certificate and the top stack entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}

def config (c : Command F) : Reserve.Config F := (c.1,0,0,0)

def weight (z : Cabinet F) (c : Command F) (b : Bool) (i : ℕ) :=
  if b then releasedCoeff (config c) z.2 c.2 i else 0 - factorAt c.1 i

def offsets (z : Cabinet F) (c : Command F) (b : Bool) : Held.Offset F :=
  fun k => if k = 0 then (0,0)
    else pointer k (stageKey (config c) (k-1)+1) (weight z c b (k-1))

abbrev nextCmd (z : Cabinet F) : Command F := (contact z,elapsed z)

theorem enter (w : Look R z P) :
    Directions (rows z) w.guide.stage.pin (closing w)
      (offsets (thin z) (nextCmd z) false) := by
  refine ⟨rfl,?_,fun i => by rw [closing,w.guide.center,sub_zero],closing_inside w⟩
  intro i
  have t : stageKey (config (nextCmd z)) i.val = (w.guide.stage.pin i).val := w.lane_head i 0
  simp only [offsets,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,t,weight,
    Bool.false_eq_true,closing]
  rw [← w.view.value]

theorem leave (w : Look R z P) :
    Directions (rows z) w.guide.stage.pin w.peel.coeff
      (offsets (thin z) (nextCmd z) true) := by
  refine ⟨rfl,?_,w.peel.shear.pinned,peeling_inside w⟩
  intro i
  have t : stageKey (config (nextCmd z)) i.val = (w.guide.stage.pin i).val := w.lane_head i 0
  have u : weight (thin z) (nextCmd z) true i.val = w.peel.coeff i := w.lane_coeff i 0
  simp only [offsets,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,t,u]

def resize (m n : ℕ) (f : Grid F) := rectangle (m+1) (n+1) f

theorem resized {v : Fin n → F} (h : Depicts m C v f) :
    Depicts m C v (resize m n f) := by
  constructor
  · intro i
    rw [resize,rectangle_in _ (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt),h.source]
  intro i k a
  rw [resize,rectangle_in _ (Nat.succ_lt_succ a) (Nat.succ_lt_succ k.isLt),h.value _ _ a]

def refresh (z : Cabinet F) (c : Command F) (f : Grid F) (b : Bool) :=
  let d := offsets z c b
  resize (rows z) (cols z) (Held.after f d d)

def advance (z : Cabinet F) (c : Command F) (f : Grid F) :=
  refresh z c (refresh z c f false) true

theorem advance_ok (w : Look R z P) (h : Depicts (rows z) C D.c f) :
    Depicts (rows (hopBack z)) (jump w C) w.peel.family.c
      (advance (thin z) (nextCmd z) f) := by
  have e : cols (thin z) = n := w.state.root.data.length
  have g : Depicts (rows z) (rotate w.guide C) (w.guide.pullRow D.c)
      (refresh (thin z) (nextCmd z) f false) := by
    unfold refresh
    rw [e]
    exact resized (first_change w h (enter w))
  rw [advance,refresh,e]
  exact resized (second_change w g (leave w))

end NR15.Small.Screen
