import NR15.Flag.TransitPaid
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

open _root_.NR15.Flag.Aux.Vessel.Win.Sweep (Past)
variable {prior : Past F}

def Scene.settings (e : Scene F N m x) : Sweep.Control F :=
  (e.plate,((Ridge.index x,e.σ,e.τ,e.code),e.a,Level.count x),lists x e.a,e.S*e.h,e.l)
def Scene.call (e : Scene F N m x) (p : Past F) (q : Slot x) (v : Dossier F)
    (M : Ramp.Rack.ListAt) (G : Grid F) : Sweep.Input F :=
  (((e.settings,p),q.val),v,M,G)

def known (p : Past F) (q : Slot x) :=
  ((p.2.2.2 (p.2.2.1 (p.1.1 ((Ridge.index x).2.2.2 q.val 0) - 1))).2.2.2)

structure Fed (d₀ : Contour e) (v : Dossier F) (prior : Past F)
    (u₀ : Starter d₀ u) : Prop where
  ready : Ready d₀ u
  cards : u.z = v.1
  tags : u.Z = v.2.1
  grid : u.L = v.2.2.1
  ref : u₀.ref = prior.2.1
  past : u₀.past = known prior q
  length : d₀.b q = prior.1.2 q.val

def Receipt.charge (a : Receipt e q) (t : ℕ) := max (e.price q t a.D) (a.cost t)

namespace Fed
variable {u₀ : Starter d₀ u} (w : Fed d₀ v₀ prior u₀)
include w

theorem input (M : Ramp.Rack.ListAt) (G : Grid F) :
    u₀.input M G = Sweep.start (e.call prior q v₀ M G) := by
  unfold Starter.input Launch.request
  rw [w.cards,w.tags,w.grid,w.length,w.ref,w.past]
  rfl

theorem take (m₀ : d₀.describes (e.room q) M) (h : d₀.valid (e.room q) G) :
    ∃ (a : Receipt e q) (y : Cargo F), a.u = u ∧ Match (d₀.save a) a ∧
      Ramp.Preserve (d₀.t q) u₀.T a.T u₀.D a.D (view u₀.entry).2.1 (view a.state).2.1 ∧
      (d₀.save a).describes (e.room q+1) y.1 ∧ (d₀.save a).valid (e.room q+1) y.2 ∧
      Sweep.advance e.C e.δ (e.call prior q v₀ M G) (file v₀ q.val a.state,y)
        (a.charge (d₀.t q)) := by
  obtain ⟨a,b,k,z,p⟩ := u₀.proceed w.ready m₀ h
  have v : Issuing v₀ a := ⟨by rw [b,w.cards],by rw [b,w.tags],by rw [b,w.grid]⟩
  have g : (d₀.save a).describes (e.room q) M := by
    rw [Contour.describes,d₀.present_save];exact m₀
  have g' : (d₀.save a).valid (e.room q) G := by
    rw [Contour.valid,d₀.lot_save];exact h
  obtain ⟨y,r,l,t⟩ := k.advance g g'
  refine ⟨a,y,b,k,z,r,l,?_,?_,(u.gates (d₀.t q) (e.shelf M) G,d₀.t q,a.state),
    ?_,rfl,⟨_,le_max_left ..,by rw [← w.input];exact p⟩,a.cost (d₀.t q),le_max_right ..,?_⟩
  · exact (a.low _).trans (le_max_right ..)
  · exact m₀.listed (q:=q) ((le_max_left ..).trans (le_max_right ..))
  · change News.Cost (q.val,a.state,v₀.2.2.1) _
    rw [← v.grid]
    have m : (e.fee q:ℝ) ≤ a.charge (d₀.t q) :=
      (show (e.fee q:ℝ) ≤ a.cost (d₀.t q) from le_max_left ..).trans (le_max_right ..)
    exact ⟨a.rate.unit.trans m,a.rate.cells.trans m,a.rate.labels.trans m,
      fun c => (a.rate.walls c).trans m⟩
  rw [b] at t
  exact t
end Fed

namespace Match
variable (v : Match d₀ a)
include v

theorem erase (m₀ : d₀.describes (e.room q+1) M)
    (h : d₀.valid (e.room q+1) G) (st : v₀.2.2.2 q.val = a.state)
    (z : d₀.b q = prior.1.2 q.val) :
    ∃ y : Cargo F, d₀.describes (e.room q) y.1 ∧ d₀.valid (e.room q) y.2 ∧
      Sweep.undo e.δ (e.call prior q v₀ M G) (v₀,y) (a.cost (d₀.t q)) := by
  obtain ⟨y,r,m,b⟩ := v.retreat m₀ h
  refine ⟨y,r,m,a.low _,m₀.listed (q:=q) (le_max_left ..),?_,rfl,_,le_rfl,?_⟩
  · apply le_trans _ (show (e.fee q:ℝ) ≤ a.cost (d₀.t q) from le_max_left ..)
    apply Nat.cast_le.mpr
    change prior.1.2 q.val ≤ _
    rw [← z]
    exact Liner.count_rows (q:=q) e.env.means ((d₀.cache.bound q).trans
      ((slot_rows e.p q false).trans (Nat.mul_le_mul_right _ (show 4 ≤ 20 by decide))))
  have w : Warm.count (Sweep.start (e.call prior q v₀ M G)) = d₀.t q := by
    change (Sail.fill (Ridge.index x,q.val) (prior.1.2 q.val)).1 = _
    rw [← z]
    exact Sail.prior (d₀.cache.bound q)
  rw [w]
  change Transit.run e.δ ((q.val,true,e.plate),(e.shelf M,G),M,d₀.t q,v₀.2.2.2 q.val) y _
  rw [st]
  exact b
end Match

end NR15.Flag.Aux.Vessel.Win
