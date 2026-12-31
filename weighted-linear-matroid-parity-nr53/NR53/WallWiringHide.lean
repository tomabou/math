import NR53.WallWiring

/-! The receiver, its predecessor and the private entrance have exact numerical tests. The stage of an entrance is counted from zero. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
open Ordinary.HI.Capture
variable {F X : Type} [Field F] [DecidableEq F] {i j k l : ℕ} {ι : Type*}
open UMP.Shell.Chain UMP.Shell.Chain.Probe
open Static Static.Records Static.Records.Plan Static.Join
open NR53.Shell (addr)
open UMP.Shell.Border
namespace Task
variable (d : Task F)
local notation "Δ" => Node d.n d.r d.N ⊕ Node d.n d.r d.N
local notation "Ξ" => UMP.Selection d.n
local notation "ρ" => d.ds.map Step2.pivot
local notation "ζ" => UMP.HI.Config.frozen (Reverse.setup d.s d.Z d.N) d.t d.a
local notation "θ" => d.t.tick d.J.val
namespace Wiring
variable {d} (w : d.Wiring)
local notation "λ₀" => lookupTip d.s d.Z d.t d.a d.H
variable {x y : d.V}
local notation "B₀" => owner d.rows
local notation "S₀" => Records.Plan.step d.rows
local notation "π₀" => UMP.Shell.Chain.project (owner d.rows)
local notation "χ₀" => collapseKey d.rows

theorem left (i : Fin d.m) :
    Router.enter w.raw (addr (.inl i)) = true := decide_eq_true i.isLt
theorem not_left (i : Fin d.m) :
    Router.enter w.raw (addr (.inr (.inl i))) = false := by
  simp [Router.enter,Router.m,raw,addr]
theorem right (i : Fin d.m) :
    Router.exit w.raw (addr (.inr (.inl i))) = true := by
  simp [Router.exit,Router.enter,Router.m,raw,addr,show d.m+i.val < 2*d.m by omega]

theorem back (i : Fin d.m) (b : Bool) :
    Router.level w.raw (addr (endAt d i b)) = (S₀) i := by
  change (w.t.items (location d.m (addr (endAt d i b)))).2.1-1 = _
  rw [loc,w.t.second];rfl

theorem entered (i : Fin d.m) (b : Bool) :
    Router.bit w.raw (addr (endAt d i b)) = d.flags (d.rows.get i) := by
  change w.bits (location d.m (addr (endAt d i b))) = _
  rw [loc,w.marked]

theorem start_test (x : d.V) :
    Router.anchor w.raw (addr x) = decide (x = start d) :=
  by
    apply Bool.eq_iff_iff.mpr
    rw [Router.anchor,decide_eq_true_eq,decide_eq_true_eq]
    exact NR53.Shell.inj.eq_iff (a := x) (b := start d)

theorem final_test (x : d.V) :
    Router.test w.raw (addr x) = decide (x = stop d) :=
  by
    apply Bool.eq_iff_iff.mpr
    rw [Router.test,decide_eq_true_eq,decide_eq_true_eq]
    exact NR53.Shell.inj.eq_iff (a := x) (b := stop d)

theorem extra (x : d.V) :
    Router.extra w.raw (addr x) = UMP.Shell.Chain.later (S₀) x := by
  rcases x with i|i|b
  · rw [Router.extra,w.left,show Router.level w.raw (addr (.inl i)) = _ from w.back i false]
    simp [UMP.Shell.Chain.later]
  · rw [Router.extra,w.not_left];rfl
  · cases b <;> simp [Router.extra,Router.enter,addr,Router.m,raw,UMP.Shell.Chain.later,show ¬2*d.m < d.m by omega,show ¬2*d.m+1 < d.m by omega]

theorem forced_eq (x y : d.V) :
    Router.follow w.raw (addr x) (addr y) = forced (B₀) (S₀) x y := by
  have off (b : Bool) : Router.enter w.raw (addr (.inr (.inr b) : d.V)) = false := by
    cases b <;> simp [Router.enter,addr,Router.m,raw,show ¬2*d.m < d.m by omega,show ¬2*d.m+1 < d.m by omega]
  have no (b : Bool) : Router.exit w.raw (addr (.inr (.inr b) : d.V)) = false := by
    cases b <;> simp [Router.exit,addr,Router.m,raw]
  rcases x with i|i|b
  · rcases y with j|j|c
    · simp [Router.follow,Router.exit,w.left,forced]
    · have e : w.id j = w.id i ↔ (B₀) j = (B₀) i :=
        ⟨w.owner_eq,congrArg w.t.key⟩
      have steps := w.back i false
      have past := w.back j true
      have a := w.tag i false
      have b := w.tag j true
      simp only [endAt,ite_true,Bool.false_eq_true,ite_false] at steps past a b
      simp [Router.follow,w.left,w.right,steps,past,a,b,e,forced]
    · simp [Router.follow,no,forced]
  · simp [Router.follow,w.not_left,forced]
  · simp [Router.follow,off,forced]

/-! Exact scalar masks for inherited entrances and forbidden contacts between exits of the same child. -/
theorem no_left (b : Bool) : Router.enter w.raw (addr (.inr (.inr b) : d.V)) = false := by
  cases b <;> simp [Router.enter,addr,Router.m,raw,show ¬2*d.m < d.m by omega,
    show ¬2*d.m+1 < d.m by omega]
theorem no_right (b : Bool) : Router.exit w.raw (addr (.inr (.inr b) : d.V)) = false := by
  cases b <;> simp [Router.exit,addr,Router.m,raw]

theorem left_exit (i : Fin d.m) : Router.exit w.raw (addr (.inl i)) = false := by
  simp [Router.exit,w.left]

theorem entrance_pin (x : d.V) :
    Router.pin w.raw (addr x) = pin d.s d.Z d.t d.a d.H d.rows ((π₀) x) := by
  rcases x with i|i|b
  · rw [Router.pin,w.left,show Router.bit w.raw (addr (.inl i)) = _ from w.entered i false]
    simp only [flags,UMP.Shell.Chain.project,Sum.map_inl,Records.Plan.owner]
    cases (d.rows.get i).owner <;> rfl
  · simp [Router.pin,w.not_left,UMP.Shell.Chain.project,pin]
  · simp [Router.pin,w.no_left,UMP.Shell.Chain.project,pin]

theorem exit_flag (i : Fin d.m) :
    Router.bit w.raw (addr (.inr (.inl i))) = d.flags (d.rows.get i) := w.entered i true

theorem is_owner (i j : Fin d.m) :
    ownerAt w.raw (addr (.inr (.inl i))) = ownerAt w.raw (addr (.inr (.inl j))) ↔
    (d.rows.get i).owner = (d.rows.get j).owner := by
  rw [show ownerAt w.raw (addr (.inr (.inl i))) = _ from w.tag i true,
    show ownerAt w.raw (addr (.inr (.inl j))) = _ from w.tag j true]
  exact ⟨w.owner_eq,congrArg w.t.key⟩

theorem deny (x y : d.V) :
    Router.deny w.raw (addr x) (addr y) =
    clash (λ₀) ((χ₀) ((π₀) x)) ((χ₀) ((π₀) y)) := by
  rcases x with i|i|(_|_) <;> rcases y with j|j|(_|_) <;>
    simp [Router.deny,Router.hidden,w.start_test,w.left_exit,w.no_right,w.right,
      start,Probe.anchor,UMP.Shell.Chain.project,collapseKey,Records.Plan.owner,w.exit_flag,
      w.is_owner,flags,-List.get_eq_getElem]
  all_goals
    first
      | rfl
      | (cases (d.rows.get i).owner <;> cases (d.rows.get j).owner <;> simp [clash])
      | (cases (d.rows.get i).owner <;> simp [clash])
      | (cases (d.rows.get j).owner <;> simp [clash])

end Wiring
end Task

end NR53.Ladder.Wall
