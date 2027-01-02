import NR15.Flag.SwallowSend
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
    {N m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ} {v : Fin N → F} {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}


namespace Launch
variable (u)
def inv (n : ℕ) (T : Mem (Station.Node F N)) (D : Mem (Station.Stroke F N)) (v : State F) :=
  Inv e.C e.A e.r e.pay e.s e.V e.ξ e.code e.stamp e.pick e.E e.Ψ q u.crew (e.cutoff q)
    u.z u.Z u.tests u.seed e.J e.l u.panel n T D v
def request (M : Ramp.Rack.ListAt) (G : Grid F) : Liner.Request F :=
  ((((e.agenda u.z,q.val),lists x e.a,e.S*e.h,e.l),u.Z,e.shelf M,G,u.L))
end Launch
namespace Scene
variable (e)
def tally (q : Slot x) (t : ℕ) := Warm.tally e.δ e.K e.R e.h e.S e.L e.p q t + 1
def price (q : Slot x) (t : ℕ) (D : Mem (Station.Stroke F N)) :=
  max (max (e.fee q:ℝ) (e.tally q t))
    (Ramp.price e.δ e.K e.R e.h e.S e.L e.p q (Ramp.law D)
      (logFactor (e.S*e.h)+1) t (e.len q-t))
end Scene

structure Starter (d₀ : Contour e) (u : Launch e q) where
  ref : Mem ℕ
  past : Cassette.History F
  T : Mem (Station.Node F N)
  D : Mem (Station.Stroke F N)
  entry : State F
  inv : u.inv (d₀.t q) T D entry
  replay : Warm.replay e.δ ((d₀.t q,ref,past),u.init) entry (e.tally q (d₀.t q))
  archive : d₀.C q = if d₀.t q = 0 then ⊥ else cabinet T (d₀.t q)
  here : ∀ i ∈ Flock.footprint e.p q (d₀.b q), d₀.W q i = rowsAt T (d₀.t q) i

def remainder (d₀ : Contour e) (u : Launch e q) :=
  Ramp.Rack.scope u.crew (d₀.t q) (e.len q-d₀.t q)

namespace Ready
variable (g : Ready d₀ u)
include g

theorem untouched (i : Fin N) (b : i ∈ Body e.p q)
    (w : i ∉ Flock.footprint e.p q (d₀.b q)) (l : d₀.t q < e.len q) :
    d₀.physical (e.room q) i = u.Y i := by
  rw [Contour.physical,Scene.room,Flock.beforehand d₀.cache g.root b (d₀.short l),
    ite_eq_right w,g.rows _ b];rfl

theorem suffix : remainder d₀ u ≤ load d₀ u := by
  rintro c j v ⟨i,h,w⟩
  have m : d₀.t q+i < e.len q := by omega
  rcases u.touch w m with z|⟨a,d,rfl,y,rfl⟩
  · exact g.seat _ _ _ (g.guests _ _ _ z)
  have t := (e.env.rota u.ready).linked
  have b : a ∈ Body e.p q := by
    have z := region_le t (show d₀.t q+i+1 ≤ Ridge.finish e.p q from m) (mem_sdiff.mp d).1
    rw [Ridge.region,ite_eq_right (lt_irrefl _)] at z
    exact z
  have l : a ∉ Flock.footprint e.p q (d₀.b q) := by
    by_cases f : d₀.b q = 0
    · simp [f]
    rw [Flock.foot t (d₀.cache.bound q) (Nat.pos_of_ne_zero f)]
    exact fun k => (mem_sdiff.mp d).2
      (region_le t (Nat.le_add_right (d₀.t q) i) k)
  exact g.seat _ _ _ (.inr ⟨a,mem_univ _,rfl,y,g.untouched a b l (by omega)⟩)
end Ready

namespace Starter
variable (u₀ : Starter d₀ u) (g : Ready d₀ u)
def input (M : Ramp.Rack.ListAt) (G : Grid F) : Warm.Pass F :=
  (u.request M G,d₀.b q,u₀.ref,u₀.past)

include u₀
theorem cold (h : d₀.t q = 0) : d₀.C q = ⊥ := u₀.archive.trans (ite_eq_left h)

theorem support (h : d₀.t q ≠ 0) :
    (u₀.T (d₀.t q)).chart.dom = ↑(Flock.footprint e.p q (d₀.b q)) := by
  obtain ⟨_,X,H,B,L,k,v,_⟩ := u₀.inv
  have t := (e.env.rota u.ready).linked
  rw [Flock.foot t (d₀.cache.bound q) (Nat.pos_of_ne_zero (mt d₀.warm.mpr h))]
  change _ = (↑(Ridge.region e.p q e.pick (d₀.t q)) : Set (Fin N))
  have e₁ : d₀.t q - 1 + 1 = d₀.t q := Nat.sub_add_cancel (Nat.pos_of_ne_zero h)
  obtain ⟨r,d,b⟩ := exists_beat (show d₀.t q-1 < Ridge.finish e.p q by
    have : d₀.t q ≤ Ridge.finish e.p q := d₀.len q
    omega)
  have l := v.latest (Nat.pos_of_ne_zero h) _ _ b
  have y := b.finalArea t
  rw [e₁] at y
  rw [v.index,y]
  exact l.1.toRim.area (E:=e.E)

include g
theorem current (l : d₀.t q < e.len q) :
    Moor.current e.s e.uid u₀.T (d₀.t q) ≤ load d₀ u := by
  by_cases h : d₀.t q = 0
  · obtain ⟨_,X,H,B,L,k,v,_⟩ := u₀.inv
    have b := v.index
    rw [h,v.seed] at b
    rw [load,ite_eq_left h,h]
    refine (direct_zero (T₀:=u₀.T) (s:=e.s) (ξ:=e.ξ)).trans ?_
    rw [b]
    rintro c i v (⟨j,m,rfl,y,rfl⟩|f)
    · left
      change d₀.lot (e.room q) c (e.ξ j.val) (u.seed.row e.E j)
      rw [physical_row u.skiff m]
      exact .inr ⟨j,mem_univ _,rfl,y,g.untouched j
        (e.env.enclose u.ready (e.first q) u.skiff m)
        (by simp [d₀.warm.mp h]) l⟩
    exact .inr f
  rintro c j v (⟨i,k,rfl,w,rfl⟩|v)
  · rw [u₀.support h] at k
    have b := Flock.foot_sub (d₀.cache.bound q) k
    refine g.seat _ _ _ (.inr ⟨i,mem_univ _,rfl,w,?_⟩)
    rw [Contour.physical,Scene.room,Flock.beforehand d₀.cache g.root b (d₀.short l),
      ite_eq_left (show i ∈ Flock.footprint e.p q (d₀.b q) from k),u₀.here i k]
    rfl
  exact g.seat _ _ _ (.inl (.inr ⟨q,g.root,trivial,by
    rw [d₀.open_now,u₀.archive,ite_eq_right h];exact v⟩))

theorem active (m₀ : d₀.describes (e.room q) M) (h : d₀.valid (e.room q) G) :
    Moor.Active e.form (remainder d₀ u) (Moor.current e.s e.uid u₀.T (d₀.t q))
      (u.gates (d₀.t q) (e.shelf M) G).2 := by
  rcases (d₀.len q).lt_or_eq with l|l
  · exact (g.covered m₀ u₀.cold h).cut g.suffix (sup_le (u₀.current g l) g.suffix)
  rintro c i v ⟨j,k,_⟩
  omega
end Starter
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


namespace Contour
variable (d₀)
def save (a : Receipt e q) : Contour e :=
  {d₀ with Y := Function.update d₀.Y q a.Y, A := Function.update d₀.A q a.arms}
theorem present_save (a : Receipt e q) :
    (d₀.save a).present (e.room q) = d₀.present (e.room q) := by
  ext r : 1
  unfold present Flock.lineUp
  split
  next h =>
    have t : r ≠ q := by intro y;subst r;exact (lt_irrefl _ h)
    exact Function.update_of_ne t _ _
  rfl

theorem previous_Y (a : Receipt e q) (n : ℕ) (l : n ≤ e.room q) (r : Slot x)
    (h : Flock.reached e.p r n) : (d₀.save a).Y r = d₀.Y r :=
  Function.update_of_ne (show r ≠ q from fun y => (h.2.trans_le l).ne (congrArg _ y)) _ _

theorem lot_save (a : Receipt e q) :
    (d₀.save a).lot (e.room q) = d₀.lot (e.room q) := by
  have u : (d₀.save a).physical (e.room q) = d₀.physical (e.room q) :=
    Flock.image_congr e.p d₀.b (d₀.previous_Y a _ le_rfl)
  rw [lot,lot,d₀.present_save,u]

theorem prior (a : Receipt e q) (r : Slot x) (y : e.room r ≤ e.room q) :
    Flock.guests e.p r e.code e.s d₀.A = Flock.guests e.p r e.code e.s (d₀.save a).A
    := by
  unfold Flock.guests Flock.stock
  congr 1
  ext c j v
  constructor
  · rintro ⟨z,u,l,h⟩
    exact ⟨z,u,l,by simpa only [save,Function.update_of_ne (show z ≠ q by
      intro g;subst z;exact (Flock.lower l).not_ge y)] using h⟩
  rintro ⟨z,u,l,h⟩
  have f : z ≠ q := by intro g;subst z;exact (Flock.lower l).not_ge y
  exact ⟨z,u,l,by simpa only [save,Function.update_of_ne f] using h⟩
end Contour

namespace Ready
variable (g : Ready d₀ u)
include g
theorem saved (a : Receipt e r) (y : e.room q ≤ e.room r) :
    Ready (d₀.save a) u := by
  refine ⟨g.root,g.guest.trans (d₀.prior a _ y),?_⟩
  intro i b
  rw [g.rows i b,Flock.preserves e.p (d₀.previous_Y a _ y)]
end Ready

namespace Starter
variable (u₀ : Starter d₀ u) (g : Ready d₀ u)
include u₀

theorem cabinets {T : Mem (Station.Node F N)}
    (h : ∀ i ≤ d₀.t q, u₀.T i = T i) : cabinet u₀.T (d₀.t q) = cabinet T (d₀.t q) := by
  have f : Warm.Trace (LinearMap.id (R:=F)) u₀.T T (d₀.t q) :=
    ⟨fun i b => congrArg Station.Node.list (h i b).symm,
      fun i b j => by rw [h i b];rfl⟩
  ext c j v
  simpa [cabinet] using (f.stable c j v).symm

include g
theorem proceed (m₀ : d₀.describes (e.room q) M) (h : d₀.valid (e.room q) G) :
    ∃ a : Receipt e q, a.u = u ∧ Match (d₀.save a) a ∧
      Ramp.Preserve (d₀.t q) u₀.T a.T u₀.D a.D (view u₀.entry).2.1 (view a.state).2.1 ∧
      Warm.path e.C e.δ (u₀.input M G) (u.gates (d₀.t q) (e.shelf M) G,d₀.t q,a.state)
        (e.price q (d₀.t q) a.D) := by
  obtain ⟨T,D,v,inv,keep,run⟩ := e.env.path u.ready (e.first q) u.skiff u.clear
    m₀.room (d₀.cache.bound q) (show time e.p q (d₀.b q) = d₀.t q from rfl)
    u₀.replay u₀.inv (u₀.active g m₀ h)
  obtain ⟨_,X,H,B,L,w,pos,rfl⟩ := inv
  let a : Receipt e q := ⟨u,T,D,X,H,B,L,w,pos⟩
  refine ⟨a,rfl,⟨g.saved a le_rfl,Function.update_self ..,Function.update_self ..,?_,?_⟩,keep,run⟩
  · have y := u₀.archive
    rw [u₀.cabinets keep.stage] at y
    exact y
  intro i b
  have y := u₀.here i b
  rw [rowsAt,keep.stage _ le_rfl] at y
  exact y
end Starter
end NR15.Flag.Aux.Vessel.Win
