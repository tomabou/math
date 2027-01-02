import NR15.Route.Travel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Route

open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo NR15.Tune NR15.Terrain NR15.Ride
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Anchor NR15.Payments
open NR15.Tenure NR15.Ages NR15.Spine
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i l m w e : ℕ} {a : Design} {p : Tools F δ}
  {V W : t.Snapshot} {X Y Z K J : Selection t.pairs} {S₀ : Selection t.rows}
  {b : Port.Book F} {h : Pitch} {c : Mem ℕ} {y : Bunch F} {u : Port.Data F}
local notation "R" => radius t
local notation "P" => a.P (radius t)
local notation "H" => a.H (radius t)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {s r : Row F}
local notation "λ₀" => pitch a t s.w s.d
local notation "V₀" => shadow t s.b K
local notation "X₀" => (Port.view t s.b).chosen
local notation "S₁" => (Port.view t s.b).live
local notation "z₀" => history t s K
local notation "J₀" => index a t s
local notation "B₀" => bid a t s.w


open NR15.Stairs.Concourse
local notation "V₁" => shadow t b J
local notation "X₁" => (Port.view t b).chosen
local notation "k₁" => distance (Port.view t s.b).chosen (Port.view t b).chosen
local notation "l₁" => distance (shadow t s.b K).marks (Port.view t b).marks
local notation "b₀" => bridge p a t s
local notation "z₁" => slide p a t s
local notation "s₁" => middle p a t s
local notation "c₁" => revise a.d 0 1 (bridge p a t s).2.1
local notation "r₁" => s.replace c y b

variable (p)

theorem walk (high : 2 ≤ a.c) (g : Current a t s S₀ K)
    (idle : Boundary.Idle t (V₀)) (ordinary : Boundary.special t s.b = false) :
    ∃ J e, Walked p a t s S₀ K (c₁) (z₁).1 (z₁).2 J e := by
  obtain ⟨task,h⟩ := g.seat
  obtain ⟨lo,hi,fresh,fresh₁,sp,spent,task',J,W,L,e,op,eq,ok,seat,flow,pay⟩ :=
    Anchor.retry p high g.floor g.well g.fresh g.window h g.soon.le g.pos g.phase.down
  change shadow t (b₀).2.2.2 J = observed W L at eq
  have wait : Boundary.Idle t (shadow t (b₀).2.2.2 J) := by rw [eq];exact op.fresh idle
  have sm := flow.window g.safe g.phase ((Nat.succ_le_of_lt lo).trans (Nat.le_add_right _ _)) (during a t)
    (show (b₀).1+1 < a.d+2 from Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.succ_le_of_lt lo)))
  obtain ⟨per,v,x,w,chosen,k,j,shift,stop⟩ :=
    Concourse.followed g.floor g.left lo g.phase.down g.tiny ok seat wait
      (sp.trans ordinary) fresh fresh₁ sm
  change (Port.view t (z₁).2).chosen = (Port.view t (b₀).2.2.2).chosen at chosen
  have marks : (Port.view t (b₀).2.2.2).marks = (Port.view t (z₁).2).marks := shift.marks
  have nodes : (shadow t (b₀).2.2.2 J).vertices = (V₀).vertices := by
    rw [eq];exact op.same.nodes.symm
  refine ⟨J,e,w,⟨task',v⟩,(flow.seq x).mono lo le_rfl,fresh₁,?_,?_,?_⟩
  · intro l le
    rw [← marks] at le
    exact spent l le
  · intro k l m y₀ z₀' bill
    refine ⟨bill.share,hi,pay m bill.share g.tiny ?_ ?_ bill.logs,per⟩
    · rw [chosen] at y₀
      exact (Nat.mul_le_mul_left _ y₀).trans bill.edits
    · rw [← marks] at z₀'
      exact (Nat.mul_le_mul_left _ z₀').trans bill.marked
  · refine ⟨W,L,k,j,?_,?_,?_⟩
    · rw [chosen];exact op
    · exact Eq.mp (congrArg (fun U => Tail.Shift t.array.matrix t.charge U (shadow t (z₁).2 J) k j) eq) shift
    · intro no
      exact (stop no).imp (fun q => q.trans_eq nodes) id




end NR15.Route
