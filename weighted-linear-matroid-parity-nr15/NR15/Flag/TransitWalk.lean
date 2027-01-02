import NR15.Flag.TransitEdge
import NR15.Run.Guard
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


namespace Sweep

def cursor (d : Bool) (n : ℕ) := if d then n-1 else n
def next (d : Bool) (n : ℕ) := if d then n-1 else n+1
def checkAt (d : Bool) (w : Input F) := (index w,cursor d (spot w))
def active (d : Bool) (w : Input F) := Flock.valid (checkAt d w)
def visit (d : Bool) (w : Input F) : Input F :=
  ((w.1.1,Flock.present (checkAt d w)),w.2)
def slide (d : Bool) (w : Input F) (y : Output F) : Input F :=
  ((w.1.1,next d (spot w)),y)

abbrev Route (F : Type) := Row (Input F) (Output F)
variable {p : Route F}

def found (d : Bool) (p : Route F) (w y : Input F) (r : ℝ) :=
  1 ≤ r ∧ y = slide d w y.2 ∧ p (visit d w) y.2 r

def stage (d : Bool) (p : Route F) (w y : Input F) (r : ℝ) :=
  1 ≤ r ∧ (active d w = true → found d p w y r) ∧
    (active d w ≠ true → y = slide d w w.2)

theorem billed (d : Bool) (h : Bill F p) : Bill F (stage d p) := by
  have f : Bill F (found d p) := by
    apply Bill.uniform
    intro I u v T g
    have b : Budget T := fun i => (g i).1
    have a := ((show Fixed F (visit (F:=F) d) by circuit).paid u b).seq
      (h.paid (b:=fun i => (v i).2) fun i => (g i).2.2)
    exact (((Fixed.var.paid u b).pair a).thenFixed (show Fixed F
      (fun x : Input F × Output F => slide d x.1 x.2) by circuit) b).congr fun i => (g i).2.1.symm
  exact Bill.by_flag (active d) (by circuit) f
    (V:=fun w y r => 1 ≤ r ∧ y = slide d w w.2)
    (Bill.fit (fun w => slide d w w.2) (by circuit) fun g => ⟨g.2.symm,g.1⟩)
    fun r => ⟨r.1,r.2.1,fun v => ⟨r.1,r.2.2 v⟩⟩

def fly (d : Bool) (p : Route F) (w : Input F × ℕ) (y : Output F) (r : ℝ) :=
  ∃ z t, Run.Walk (stage d p) w.1 (z,y) t w.2 ∧ t+1 ≤ r

private def march (d : Bool) (p : Route F) (w y : Input F × ℕ) (r : ℝ) :=
  stage d p w.1 y.1 r ∧ w.2 = y.2+1
private def test (w : Input F × ℕ) := decide (0 < w.2)

theorem paid_fly (d : Bool) (h : Bill F p) : Bill F (fly d p) := by
  have g : Bill F (march d p) := by
    apply Bill.uniform
    intro I u v T r
    have b : Budget T := fun i => (r i).1.1
    have a := Fixed.var.paid (F:=F) u b
    have t := a.fst.seq ((billed d h).paid (b:=fun i => (v i).1) fun i => (r i).1)
    exact t.pair ((a.snd.thenFixed (show Fixed F (fun n : ℕ => n-1) by circuit) b).congr
      fun i => by rw [(r i).2];simp)
  have lift : ∀ {u v : Input F} {t n}, Run.Walk (stage d p) u v t n → ∀ k,
      Run.Walk (march d p) (u,k+n) (v,k) t n := by
    intro u v t n r
    induction r with
    | nil => exact fun _ => .nil _
    | cons a _ ih => exact fun k => .cons ⟨a,rfl⟩ (ih k)
  apply Bill.uniform
  intro I u v T r
  choose z t w l using r
  have b : Budget T := fun i => by
    have j := (w i).sum fun t => t.1
    exact (by linarith [Nat.cast_nonneg (α:=ℝ) (u i).2] : 1 ≤ t i+1).trans (l i)
  have a := Fixed.var.paid (F:=F) u b
  have j := a.pair a.snd
  have g' := g.stop (test:=test) (by circuit) (fun t => by
    exact ⟨by simp [test,t.2],t.1.1⟩)
  have t' := j.seq (g'.paid (b:=fun i => ((z i,v i),0)) fun i =>
    ⟨_,_,by simpa only [Nat.zero_add] using lift (w i) 0,le_rfl,rfl,l i⟩)
  exact t'.fst.snd
end Sweep
end NR15.Flag.Aux.Vessel.Win
