import NR15.Flag.SwallowSupply
import NR15.Flag.FlockClock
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

abbrev Plate := Flock.Labels × ℕ
abbrev Cargo (F : Type) := Ramp.Rack.ListAt × Grid F
def Scene.plate (e : Scene F N m x) : Plate :=
  (Flock.labels N x e.ξ e.code,extentCount x)
def catalog (p : Plate) (M : Ramp.Rack.ListAt) := Flock.frame p.1 (M,0,p.2)
def PriceList (p : Plate) (M : Ramp.Rack.ListAt) (w : ℝ) :=
  ∀ c, ((Flock.lands p.1 c + Mix.tally (Ramp.Rack.batch (M,0,p.2) c):ℕ):ℝ) ≤ w
theorem paid_catalog {I : Type} {z : I → Plate × Ramp.Rack.ListAt} {T : I → ℝ}
    (b : Budget T) (v : ∀ i, PriceList (z i).1 (z i).2 (T i)) :
    Paid F z (fun i => catalog (z i).1 (z i).2) T := by
  have u : Fixed F (fun z : Plate × Ramp.Rack.ListAt => (z.1.1,z.2,(0:ℕ),z.1.2)) := by circuit
  exact (u.paid z b).seq (Flock.paid_frame b
    (fun i c => (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (v i c))
    (fun i c => (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (v i c)) v)

theorem Contour.describes.listed {w : ℝ} (m₀ : d₀.describes n M)
    (h : (e.fee q:ℝ) ≤ w) : PriceList e.plate M w :=
  fun c => (Nat.cast_le.mpr (m₀.paid q c)).trans h

namespace Transit
abbrev Job (F : Type) := (ℕ × Bool × Plate) × (Mix.Shelf × Grid F) × Ramp.Rack.ListAt × ℕ × State F
abbrev Pre (F : Type) := Job F × Mix.Shelf
def state (x : Job F) := x.2.2.2.2
def step (x : Job F) := x.2.2.2.1
def dir (x : Job F) := x.1.2.1
def test (x : Job F) := decide (step x < (state x).1.1.1.2.1)
def tour (x : Job F) : Signal.Tour F := (step x,(state x).1.1.1.2,(state x).2.2.2)
def plan (x : Pre F) : Signal.Plan F := (state x.1,step x.1,x.2)
def remap (x : Pre F) := Flock.setAt x.1.2.2.1 x.1.1.1
  (if dir x.1 then (if step x.1 = 0 then Flock.blank else x.2) else Signal.allArms (plan x))
def gather (x : Pre F) := catalog x.1.1.2.2 (remap x)
def version (x : Pre F) (c : Mix.Shelf) : Signal.Job F :=
  (plan x,dir x.1,(x.1.2.1.1,c),x.1.2.1.2)
def prep (x : Job F) := (x,Signal.seen (tour x))
def skip (x : Job F) := (x.2.2.1,x.2.1.2)

structure Priced (δ : ℝ) (x : Job F) (y : Cargo F) (t : ℝ) : Prop where
  unit : 1 ≤ t
  small : ∃ n, 0 < n ∧ Signal.Small (tour x) n ∧ (((step x + 1)*n:ℕ):ℝ) ≤ t
  list : PriceList x.1.2.2 (remap (prep x)) t
  mapped : y.1 = remap (prep x)
  done : Signal.done δ (version (prep x) (gather (prep x))) y.2 t

def run (δ : ℝ) (x : Job F) (y : Cargo F) (t : ℝ) :=
  if test x then Priced δ x y t else 1 ≤ t ∧ y = skip x

theorem paid_priced (g : 0 < δ) : Bill F (Priced (F:=F) δ) := by
  apply Bill.uniform
  intro I x y T v
  have b : Budget T := fun i => (v i).unit
  choose n f u h using fun i => (v i).small
  have z : Fixed F (tour (F:=F)) := by circuit
  have p : Paid F x (prep ∘ x) T := (Fixed.var.paid x b).pair
    ((z.paid x b).seq (Signal.paid_seen b
      (U₁:=fun i => (n i:ℝ)) (fun i => Nat.one_le_cast.mpr (f i))
      u (fun _ => le_rfl) (fun i => by simpa [tour,Nat.cast_mul] using h i)))
  have q := p.thenFixed (show Fixed F (remap (F:=F)) by circuit) b
  have a := (Fixed.var.fst.snd.snd.paid (F:=F) x b).pair q
  have c := a.seq (paid_catalog b fun i => (v i).list)
  have r := (p.pair c).thenFixed (show Fixed F (fun z : Pre F × Mix.Shelf =>
    version z.1 z.2) by circuit) b
  exact (q.congr (fun i => (v i).mapped.symm)).pair
    (r.seq ((Signal.paid_done g).paid fun i => (v i).done))

theorem paid (g : 0 < δ) : Bill F (run (F:=F) δ) := by
  have w : Bill F (fun x : Job F => fun y t => 1 ≤ t ∧ y = skip x) := by
    apply Bill.uniform
    intro I x y T h
    exact (((show Fixed F (skip (F:=F)) by circuit).paid x
      (fun i => (h i).1))).congr (fun i => (h i).2.symm)
  apply Bill.by_flag test (by circuit) (paid_priced g) w
  intro x y t h
  unfold run at h
  split at h
  next l => exact ⟨h.unit,fun _ => h,fun k => (k l).elim⟩
  next l => exact ⟨h.1,fun k => (l k).elim,fun _ => h⟩
end Transit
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

variable {B : Mix.Shelf} {G' : Grid F}

namespace Receipt
variable (a)
def job (t : ℕ) (d : Bool) (B : Mix.Shelf) (G : Grid F) (M : Ramp.Rack.ListAt) :
    Transit.Job F := ((q.val,d,e.plate),(B,G),M,t,a.state)

theorem low (t : ℕ) : 1 ≤ a.cost t := by
  have y : 1 ≤ (e.fee q:ℝ) := Nat.one_le_cast.mpr (Liner.unit e.env.means)
  exact y.trans (le_max_left ..)

theorem flag (d : Bool) :
    Transit.test (a.job t d B G M) = true ↔ t < e.len q := by
  change decide (t < (Sail.plan (Ridge.index x,q.val)).1) = true ↔ _
  rw [decide_eq_true_eq,Sail.last (p:=e.p)]
  rfl

theorem moving (h : t < e.len q) (d : Bool)
    (list : d₀.describes n M') (m : M' = Transit.remap (Transit.prep (a.job t d B G M)))
    (f : a.doneAt t d B (e.shelf M') G) :
    Transit.run e.δ (a.job t d B G M) (M',a.output t d B (e.shelf M') G) (a.cost t) := by
  rw [Transit.run,ite_eq_left ((a.flag d).mpr h)]
  refine ⟨a.low t,⟨Ridge.rows e.p q false,rows_pos ..,(e.env.signal a.done h).1,?_⟩,
    ?_,m,?_⟩
  · apply le_trans _ (le_max_left ..)
    apply Nat.cast_le.mpr
    apply Liner.piece e.env.means
    have y : t+1 ≤ e.S*e.h := h.trans_le
      ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (show 0 < 6 by decide)).trans (e.env.height q)))
    exact (Nat.mul_le_mul_right _ y).trans (Nat.le_mul_of_pos_left _ (by decide))
  · rw [← m]
    exact list.listed (q:=q) (le_max_left ..)
  subst M'
  exact f

theorem skip (b : t = e.len q) (d : Bool) :
    Transit.run e.δ (a.job t d B G M) (M,G) (a.cost t) := by
  rw [Transit.run,ite_eq_right (fun y => b.not_lt ((a.flag d).mp y))]
  exact ⟨a.low _,rfl⟩
end Receipt

namespace Match
variable (v : Match d₀ a)
include v

theorem advance (m₀ : d₀.describes (e.room q) M) (h : d₀.valid (e.room q) G) :
    ∃ y : Cargo F, d₀.describes (e.room q+1) y.1 ∧ d₀.valid (e.room q+1) y.2 ∧
      Transit.run e.δ (a.job (d₀.t q) false (a.u.gates (d₀.t q) (e.shelf M) G).1
        (a.u.gates (d₀.t q) (e.shelf M) G).2 M) y (a.cost (d₀.t q)) := by
  rcases (d₀.len q).lt_or_eq with l|l
  · have m₁ := v.forward m₀
    obtain ⟨u,w⟩ := v.run l m₀ m₁ h
    exact ⟨(_, _),m₁,w,a.moving l false m₁ rfl u⟩
  obtain ⟨b,c⟩ := v.stable l
  refine ⟨(M,G),?_,?_,?_⟩
  · change d₀.describes _ M
    rw [Contour.describes,c]
    exact m₀
  · rw [Contour.valid,b];exact h
  rw [Launch.gates,ite_eq_right (l.trans_ne (e.nonempty q).ne')]
  exact a.skip l false

theorem retreat (m₀ : d₀.describes (e.room q+1) M) (h : d₀.valid (e.room q+1) G) :
    ∃ y : Cargo F, d₀.describes (e.room q) y.1 ∧ d₀.valid (e.room q) y.2 ∧
      Transit.run e.δ (a.job (d₀.t q) true (e.shelf M) G M) y (a.cost (d₀.t q)) := by
  rcases (d₀.len q).lt_or_eq with l|l
  · have m₁ := v.short l m₀
    obtain ⟨u,w⟩ := v.undo l m₀ m₁ h
    exact ⟨(_, _),m₁,w,a.moving l true m₁ rfl u⟩
  obtain ⟨b,c⟩ := v.stable l
  refine ⟨(M,G),?_,?_,a.skip l true⟩
  · rw [Contour.describes,c] at m₀
    exact m₀
  rw [Contour.valid,b] at h
  exact h

end Match
end NR15.Flag.Aux.Vessel.Win
