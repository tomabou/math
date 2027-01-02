import NR15.Flag.TransitLedger
import NR15.Flag.WarmFromArchive
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}


structure Change (e₂ : Scene F N₂ m₂ x₂) (e : Scene F N m x)
    (evt : Log) (hits : Set (Fin N₂)) (α : Fin N₂ → Fin N)
    (π : (Fin N₂ → F) →ₗ[F] (Fin N → F)) : Prop where
  δ : e₂.δ = e.δ
  same : e₂.C = e.C
  clock : e.moment = e₂.clock
  stamps : e.stamp = Ridge.move e₂.p e.p evt α e₂.clock e₂.stamp
  kept : Retained x₂ x evt α hits
  choice : ∀ q₂ q, Lift e₂.p e.p evt α q₂ q → e.pick q = α (e₂.pick q₂)
  leg : Legs x₂ evt α e₂.a e.a e₂.code e.code
  shade : ∀ i, Aux.survives x₂ evt i → e.s (α i) = e₂.s i
  swap : ∀ q₂ q, Lift e₂.p e.p evt α q₂ q →
    Exchange x₂ x e₂.p q₂ q e₂.E e.E α π

namespace Change
variable (g : Change e₂ e evt hits α π)

def after (e₂ : Scene F N₂ m₂ x₂) := Zone.base e₂.K e₂.clock 0
def priorB (e₂ : Scene F N₂ m₂ x₂) (e : Scene F N m x) (evt : Log)
    (α : Fin N₂ → Fin N) := Ridge.base e₂.p e.p evt α
def link (e₂ : Scene F N₂ m₂ x₂) (e : Scene F N m x) (evt : Log)
    (α : Fin N₂ → Fin N) (q₂ : Slot x₂) (q : Slot x) :=
  Ridge.paired e₂.p e.p evt α q₂ q

include g
theorem schedule (r : root e.p q) :
    Schedule e.p e.stamp q e.moment (time e.p q (priorB e₂ e evt α q)) := by
  rw [g.stamps,g.clock]
  exact moved_schedule e₂.p e.p e₂.env.inc g.kept e₂.env.age r

theorem start : after e₂ = e.level := by
  unfold after Scene.level Scene.K
  rw [g.clock,g.leg.room]

theorem dates (j : Slot x₂) (k : Slot x) (h : Lift e₂.p e.p evt α j k) :
    e.stamp k = e₂.stamp j := by
  rw [g.stamps]
  exact h.same_stamp e₂.p e.p e₂.env.inc g.kept

theorem companion (a₂ : Receipt e₂ q₂) (u : Launch e q) (j : Slot x₂) (k : Slot x)
    (h : Lift e₂.p e.p evt α j k)
    (s : Supplied e₂.p e.p evt α π j k a₂.u.Q u.Q e₂.code a₂.u.z u.z) :
    Companion e₂.p e.p evt hits α π j k e₂.stamp e.stamp e₂.pick e.pick
      e₂.E e.E e₂.s e.s e₂.a e.a e₂.code e.code a₂.u.Q u.Q a₂.u.z u.z :=
  ⟨e₂.env.inc,g.kept,h,g.dates,g.choice _ _ h,g.leg.room,g.leg,g.shade,g.swap _ _ h,s⟩

theorem letters {d₂ : Contour e₂} (h : Published d₂ v₂.1 a₂)
    (z : TagTree.Agrees v₂.1.2.1 u.Z e.level) (i : ℕ) (l : i < e₂.len q₂) :
    TagTree.Agrees a₂.B u.Z (a₂.X (i+1)).limit := by
  have m : (a₂.X (i+1)).limit ≤ e₂.stop q₂ :=
    (a₂.done.log.rise _ l).trans a₂.finished.cap
  have g' : e₂.stop q₂ ≤ after e₂ := Zone.before
    (rank_small e₂.fit.dim e₂.p _) (e₂.env.age.limit _)
  intro j v
  exact (z _ (v.trans_le (m.trans (g'.trans_eq g.start)))).trans
    (h.letters j (v.trans_le m))
end Change
end NR15.Flag.Aux.Vessel.Win

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}


namespace Change
variable (g : Change e₂ e evt hits α π)
def Links (g : Change e₂ e evt hits α π)
    (a₂ : Receipt e₂ q₂) (u : Launch e q) :=
  ∀ j k, under e₂.p q₂ j → under e.p q k → Lift e₂.p e.p evt α j k →
    Supplied e₂.p e.p evt α π j k a₂.u.Q u.Q e₂.code a₂.u.z u.z ∧
    ∀ i ∈ Fold.Core e₂.p j, u.Y (α i) = π (a₂.u.Y i)

def startAt (e₂ : Scene F N₂ m₂ x₂) (e : Scene F N m x) (evt : Log)
    (α : Fin N₂ → Fin N) (q : Slot x) := time e.p q (priorB e₂ e evt α q)

set_option maxHeartbeats 940000 in
include g in
theorem copy {d₂ : Contour e₂} (h : Published d₂ v₂.1 a₂)
    (z : TagTree.Agrees v₂.1.2.1 u.Z e.level)
    (k : root e.p q) (p₀ : Ridge.paired e₂.p e.p evt α q₂ q) (v : g.Links a₂ u) :
    ∃ T D y, u.inv (startAt e₂ e evt α q) T D y ∧
      Warm.replay e.δ ((startAt e₂ e evt α q,evt.1,a₂.w.2),u.init) y
        (e.tally q (startAt e₂ e evt α q)) ∧
      Warm.Recalled x₂ evt α π a₂.T T a₂.D D (startAt e₂ e evt α q) := by
  have old : Atlas e.δ e.C e₂.A e₂.r e₂.pay e₂.s e₂.V e₂.ξ e₂.σ e₂.τ
      e₂.code e₂.stamp e₂.pick e₂.E e₂.Ψ e₂.alt e₂.R e₂.h e₂.S e₂.L e₂.J e₂.l e₂.clock :=
    by rw [← g.δ,← g.same];exact e₂.env
  have done : Position e.C e₂.A e₂.r e₂.pay e₂.s e₂.V e₂.ξ e₂.code e₂.stamp e₂.pick
      e₂.E e₂.Ψ q₂ a₂.u.crew (e₂.cutoff q₂) a₂.u.z a₂.u.Z a₂.u.tests a₂.u.seed e₂.J e₂.l
      (e₂.len q₂) a₂.T a₂.D a₂.X a₂.H a₂.B a₂.L a₂.w :=
    by rw [← g.same];exact a₂.done
  have pos := (common_span old k h.root p₀ g.kept).1
  obtain ⟨r,t,b,x₀,m,x₁⟩ := concurrent e₂.p e.p e₂.env.inc g.kept h.root k p₀ pos
  obtain ⟨rfl,_⟩ := x₀.unique (e₂.first q₂)
  obtain ⟨rfl,_⟩ := x₁.unique (e.first q)
  obtain ⟨y,w⟩ := v _ _ (e₂.first q₂).sub (e.first q).sub m
  have env := g.companion a₂ u _ _ m y
  obtain ⟨pair,lim⟩ := env.launch e.env old u.ready a₂.u.ready
    (e.first q) (e₂.first q₂) u.skiff a₂.u.skiff w
  have first := e.env.started u.ready (e.first q) u.skiff u.clear
  have seed := seeded (e.first q) u.skiff (e.env.hears u.ready (e.first q) u.skiff u.clear)
  refine restored_prefix e.env old u.ready a₂.u.ready seed k h.root p₀ g.kept ?_ done
    (g.letters h z) first pair lim (g.schedule k).start
  intro j t a b h
  obtain ⟨s,r⟩ := v j t a b h
  exact ⟨g.companion a₂ u _ _ h s,fun _ h => r _ (mem_sdiff.mp h).1⟩
end Change
end NR15.Flag.Aux.Vessel.Win
