import NR15.Flag.SwallowArea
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
    {N m n i j k l h o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ} {v : Fin N → F} {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}


structure Contour (e : Scene F N m x) where
  b : Slot x → ℕ
  cache : Flock.Cache e.p b
  W : Slot x → Fin N → Fin N → F
  C : Slot x → Mix.Reg F N
  Y : Slot x → Fin N → Fin N → F
  A : Slot x → Mix.Reg F N

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

namespace Contour
variable (d₀)
def t (q : Slot x) := time e.p q (d₀.b q)
def present (n : ℕ) := Flock.lineUp e.p d₀.A d₀.C n
def physical (n : ℕ) := Flock.imageAt e.p d₀.b d₀.Y d₀.W n
def lot (n : ℕ) := Flock.lot e.p e.code e.s e.ξ (d₀.present n) (d₀.physical n)
def spare (q : Slot x) :=
  Flock.spare e.p q e.code e.s e.ξ (d₀.present (e.room q)) (d₀.physical (e.room q))
def describes (n : ℕ) (M : Ramp.Rack.ListAt) := Flock.Trunk e.p e.K e.J e.stamp (d₀.present n) M
def valid (n : ℕ) (G : Grid F) := Mix.Covers e.form (d₀.lot n) (d₀.lot n) G
theorem len (q : Slot x) : d₀.t q ≤ e.len q := (regular _ _).mono (d₀.cache.bound q) le_rfl
theorem short (w : d₀.t q < e.len q) : d₀.b q < pos e.p q + 1 :=
  lt_of_le_of_ne (d₀.cache.bound q) (fun y => w.ne (congrArg (time e.p q) y))
theorem warm : d₀.t q = 0 ↔ d₀.b q = 0 := by
  unfold t
  cases d₀.b q
  · simp [time]
  rw [time_next,Ridge.width]
  split <;> omega

theorem open_now (q : Slot x) : d₀.present (e.room q) q = d₀.C q :=
  ite_eq_right (lt_irrefl _)
theorem closed_now (q : Slot x) : d₀.present (e.room q+1) q = d₀.A q :=
  ite_eq_left (Nat.lt_succ_self _)
theorem outside (r : Slot x) (l : r ≠ q) :
    d₀.present (e.room q+1) r = d₀.present (e.room q) r := by
  have t : Flock.ticket e.p r ≠ Flock.ticket e.p q := fun v => l (Flock.ticket_inj e.p v)
  unfold present Flock.lineUp Scene.room
  split <;> split <;> first | rfl | omega

theorem front (q₂ : root e.p q) : d₀.lot (e.room q) =
    d₀.spare q ⊔ Flock.slice e.p q e.s e.ξ (d₀.physical (e.room q)) (d₀.C q) := by
  rw [lot,Flock.split q₂,d₀.open_now]
  rfl

theorem back (q₂ : root e.p q) : d₀.lot (e.room q+1) =
    d₀.spare q ⊔ Flock.slice e.p q e.s e.ξ (d₀.physical (e.room q+1)) (d₀.A q) := by
  rw [lot,Flock.split q₂,d₀.closed_now]
  congr 1
  refine Flock.spare_congr (fun r _ h => d₀.outside r h) ?_
  intro i h
  exact Flock.unowned d₀.cache (fun r _ u => by rw [Flock.ticket_inj _ u];exact h)

theorem guests (q : Slot x) (l : n = e.room q ∨ n = e.room q+1) :
    Flock.guests e.p q e.code e.s d₀.A ≤ d₀.lot n := Flock.guest_sub l

end Contour

structure Ready (d₀ : Contour e) (u : Launch e q) : Prop where
  root : root e.p q
  guest : u.Q = Flock.guests e.p q e.code e.s d₀.A
  rows : ∀ i ∈ Body e.p q, u.Y i = Flock.settled e.p d₀.Y (e.room q) i

structure Match (d₀ : Contour e) (a : Receipt e q) : Prop extends Ready d₀ a.u where
  full : d₀.Y q = a.Y
  after : d₀.A q = a.arms
  archive : d₀.C q = if d₀.t q = 0 then ⊥ else cabinet a.T (d₀.t q)
  here : ∀ i ∈ Flock.footprint e.p q (d₀.b q), d₀.W q i = rowsAt a.T (d₀.t q) i

namespace Receipt
variable (a)
theorem cabinet_zero : cabinet a.T 0 = cargo e.E a.u.seed := by
  ext c i v
  unfold cabinet Mix.cabinet
  rw [Weave.saved_zero]
  unfold cargo
  have eq : (Station.Node.list ∘ a.T) 0 = a.u.seed.packet := by
    rw [Function.comp_apply,a.done.past 0 (Nat.zero_le _),a.done.seed];rfl
  rw [← eq]
  apply and_congr_right
  intro t
  have z : ∃ i₀, Weave.Last (Station.Node.list ∘ a.T) c 0 i₀ i := ⟨0,.inl ⟨rfl,t⟩⟩
  have m : z.choose = 0 := z.choose_spec.elim And.left
    (fun w => (Nat.not_lt_zero _ w.1).elim)
  rw [Weave.archive,dite_eq_left z,m]
  simp only [Function.comp_apply,a.done.past 0 (Nat.zero_le _),a.done.seed]
  rfl
end Receipt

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
    {N m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ} {v : Fin N → F} {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}


namespace Match
variable (v₀ : Match d₀ a)
include v₀
theorem forward (m : d₀.describes (e.room q) M) :
    d₀.describes (e.room q+1) (Flock.setAt M q.val a.w.1.2.2) := by
  apply m.replace v₀.root
  · change Flock.Framed _ _ _ _ _ (d₀.present _ _) _
    rw [d₀.closed_now,v₀.after]
    exact a.full
  exact fun r l _ => (d₀.outside r l).symm

theorem before (i : Fin N) (b : i ∈ Body e.p q) (h : d₀.t q < e.len q) :
    d₀.physical (e.room q) i = (a.display (d₀.t q)).atRow i := by
  rw [Contour.physical,Scene.room,Flock.beforehand d₀.cache v₀.root b (d₀.short h),
     a.present (t:=d₀.t q) (d₀.cache.bound q) rfl b]
  split
  next e => exact v₀.here i e
  exact (v₀.rows _ b).symm

theorem complete (h : d₀.t q < e.len q) :
    d₀.lot (e.room q+1) = d₀.spare q ⊔ a.reg (e.len q) := by
  rw [a.final,d₀.back v₀.root,v₀.after]
  congr 1
  apply Flock.slice_congr _ rfl
  intro i b
  rw [Contour.physical,Scene.room,Flock.afterward d₀.cache v₀.root b (d₀.short h),v₀.full]

theorem previous (h : d₀.t q < e.len q) (w : d₀.t q ≠ 0) :
    d₀.lot (e.room q) = d₀.spare q ⊔ a.reg (d₀.t q) := by
  rw [a.registry_at h.le,d₀.front v₀.root,v₀.archive,ite_eq_right w]
  exact congrArg _ (Flock.slice_congr (fun i b => v₀.before i b h) rfl)

theorem given (h : d₀.t q < e.len q) (w : d₀.t q = 0) :
    d₀.lot (e.room q) ⊔ cargo e.E a.u.seed = d₀.spare q ⊔ a.reg (d₀.t q) := by
  rw [a.registry_at h.le,d₀.front v₀.root,v₀.archive,ite_eq_left w,
    Flock.slice_congr (fun i b => v₀.before i b h) rfl]
  rw [w,a.cabinet_zero,Flock.slice,Flock.slice,sup_bot_eq,sup_assoc]

theorem short (h : d₀.t q < e.len q) (m : d₀.describes (e.room q+1) M) :
    d₀.describes (e.room q) (Flock.setAt M q.val (if d₀.t q = 0 then Flock.blank
      else (a.plan (d₀.t q)).2.2)) := by
  apply m.replace v₀.root
  · change Flock.Framed _ _ _ _ _ (d₀.present _ _) _
    rw [d₀.open_now,v₀.archive]
    split
    · exact Flock.empty _ _ _ _ _
    exact a.framed h.le (a.pass h).short
  exact fun r l _ => d₀.outside r l

theorem stable (h : d₀.t q = e.len q) :
    d₀.lot (e.room q+1) = d₀.lot (e.room q) ∧
      d₀.present (e.room q+1) = d₀.present (e.room q) := by
  have b := d₀.cache.bound q
  have l : d₀.b q = pos e.p q+1 := by
    by_contra y
    exact (show d₀.t q < e.len q from ((regular e.p q).inc _ (lt_of_le_of_ne b y)).trans_le ((regular e.p q).mono (lt_of_le_of_ne b y) le_rfl)).ne h
  have g : d₀.present (e.room q+1) = d₀.present (e.room q) := by
    ext r : 1
    by_cases m : r=q
    · rw [m,d₀.closed_now,d₀.open_now,v₀.archive,h,ite_eq_right (e.nonempty q).ne',v₀.after]
      rfl
    exact d₀.outside _ m
  refine ⟨?_,g⟩
  rw [Contour.lot,Contour.lot,g]
  congr 1
  ext i : 1
  apply Flock.paint_congr
  · intro r
    by_cases t : r=q
    · rw [t,Flock.holds,Flock.holds,Scene.room,Flock.before (n:=Flock.ticket e.p q+1) (Nat.lt_succ_self _),Flock.after le_rfl,l]
    have z : Flock.ticket e.p r ≠ Flock.ticket e.p q := fun v => t (Flock.ticket_inj e.p v)
    unfold Scene.room Flock.holds Flock.front
    split <;> split <;> first | rfl | omega
  intro r k
  by_cases t : r=q
  · subst r
    rw [Scene.room,Flock.roll,Flock.roll,ite_eq_left (Nat.lt_succ_self _),
      ite_eq_right (lt_irrefl _),v₀.full]
    rw [v₀.here _ (by
      rw [Flock.holds,Scene.room,Flock.before (n:=Flock.ticket e.p q+1) (Nat.lt_succ_self _)] at k
      rw [l];exact k.2),h]
    rfl
  have z : Flock.ticket e.p r ≠ Flock.ticket e.p q := fun v => t (Flock.ticket_inj e.p v)
  unfold Scene.room Flock.roll
  split <;> split <;> first | rfl | omega

end Match
end NR15.Flag.Aux.Vessel.Win
