import NR15.Flag.SwallowGood
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ} {v : Fin N → F} {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}


namespace Receipt
variable (a)
def fare (t : ℕ) :=
  Ramp.Public.fare e.δ e.K e.R e.h e.S e.L e.p q (Ramp.law a.D) t (e.len q-t)
def cost (t : ℕ) := max (e.fee q:ℝ) (a.fare t)
def output (t : ℕ) (d : Bool) (in₀ out₀ : Mix.Shelf) (G : Grid F) :=
  twice (Signal.draft (a.plan t,d,(in₀,out₀),G))
def doneAt (t : ℕ) (d : Bool) (in₀ out₀ : Mix.Shelf) (G : Grid F) :=
  Signal.done e.δ (a.plan t,d,(in₀,out₀),G) (a.output t d in₀ out₀ G) (a.cost t)

variable {P P' U₀ : Mix.Reg F N} {in₀ out₀ : Mix.Shelf}

theorem transfer (h : t < e.len q) (d : Bool)
    (src : Good e P in₀) (dst : Good e P' out₀)
    (scope : a.reg (Signal.sourceIndex d t (e.len q)) ≤ P) (add : a.u.Q ≤ P)
    (keep : U₀ ≤ P) (finish : P' ≤ U₀ ⊔ a.reg (Signal.sourceIndex (!d) t (e.len q)))
    (free : Mix.Away U₀ (Signal.transfer (a.plan t) d).2)
    (old : Mix.Covers e.form P P G) :
    a.doneAt t d in₀ out₀ G ∧ Mix.Covers e.form P' P' (a.output t d in₀ out₀ G) :=
  (a.pass h).update (dir:=d) a.external src.length dst.length src.orderly dst.orderly
    src.indexed dst.indexed src.valid scope add keep finish free old

end Receipt

namespace Match
variable (v₀ : Match d₀ a) (h₀ : d₀.t q < e.len q)
include v₀ h₀

theorem before_load : load d₀ a.u = d₀.spare q ⊔ a.reg (d₀.t q) := by
  unfold load
  split
  next h => exact v₀.given h₀ h
  next h => exact v₀.previous h₀ h

omit h₀ in
theorem spare (m₀ : d₀.describes (e.room q) M)
    {P : Mix.Reg F N} {Y : Fin N → Fin N → F} {b : Mix.Shelf}
    (w : Flock.Secure e.p e.K e.stamp q P)
    (k : Mix.Indexed b (Flock.slice e.p q e.s e.ξ Y P)) : Mix.Away (d₀.spare q) b :=
  Flock.leave e.keys v₀.root (fun r y _ => Flock.Trunk.secure m₀ r y) w k.records

omit h₀ in
theorem cold (u : d₀.t q = 0) : d₀.C q = ⊥ := v₀.archive.trans (ite_eq_left u)

theorem run (m₀ : d₀.describes (e.room q) M)
    (m₁ : d₀.describes (e.room q+1) M') (h : d₀.valid (e.room q) G) :
    let entry := a.u.gates (d₀.t q) (e.shelf M) G
    a.doneAt (d₀.t q) false entry.1 (e.shelf M') entry.2 ∧
      d₀.valid (e.room q+1) (a.output (d₀.t q) false entry.1 (e.shelf M') entry.2) := by
  have w := v₀.toReady.available (G:=G) m₀ v₀.cold
  have b := v₀.toReady.covered m₀ v₀.cold h
  have l := (a.pass h₀).each false
  have r : Mix.Indexed (Signal.transfer (a.plan (d₀.t q)) false).2 (a.reg (e.len q)) := l.2
  rw [a.final] at r
  have t := v₀.spare m₀ a.full.toSecure r
  have z := v₀.before_load h₀
  exact a.transfer h₀ false w m₁.good
    (le_sup_right.trans z.ge) (v₀.toReady.guests.trans v₀.toReady.seat)
    (le_sup_left.trans z.ge) (v₀.complete h₀).le t b

theorem undo (m₀ : d₀.describes (e.room q+1) M)
    (m₁ : d₀.describes (e.room q) M') (h : d₀.valid (e.room q+1) G) :
    a.doneAt (d₀.t q) true (e.shelf M) (e.shelf M') G ∧
      d₀.valid (e.room q) (a.output (d₀.t q) true (e.shelf M) (e.shelf M') G) := by
  have l := (a.pass h₀).each true
  have r : Mix.Indexed (Signal.transfer (a.plan (d₀.t q)) true).2 (a.reg (d₀.t q)) := l.2
  rw [a.registry_at h₀.le] at r
  have t := v₀.spare m₁ (a.framed h₀.le (a.pass h₀).short).toSecure r
  have z := v₀.complete h₀
  exact a.transfer h₀ true m₀.good m₁.good
    (le_sup_right.trans z.ge) v₀.toReady.after (le_sup_left.trans z.ge)
    (v₀.toReady.seat.trans (v₀.before_load h₀).le) t h
end Match
end NR15.Flag.Aux.Vessel.Win
