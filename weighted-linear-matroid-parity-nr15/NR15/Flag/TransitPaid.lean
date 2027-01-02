import NR15.Flag.Transit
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
abbrev Control (F : Type) :=
  Plate × (Sail.Chart F × Fold.Panel F × ℕ) × Lists F × ℕ × ℕ
abbrev Past (F : Type) := Borders × Mem ℕ × Mem ℕ × Mem (State F)
abbrev Deck (F : Type) := Control F × Past F
abbrev Output (F : Type) := Dossier F × Cargo F
abbrev Input (F : Type) := (Deck F × ℕ) × Output F

def setup (u : Input F) := u.1.1.1
def previous (u : Input F) := u.1.1.2
def spot (u : Input F) := u.1.2
def old (u : Input F) := u.2.1
def stack (u : Input F) := u.2.2.1
def G₀ (u : Input F) := u.2.2.2
def boundary (u : Input F) := (previous u).1.2 (spot u)
def index (u : Input F) := (setup u).2.1.1.1
def origin (u : Input F) := (index u).2.2.2 (spot u) 0
def hub (u : Input F) := (previous u).2.2.1 ((previous u).1.1 (origin u)-1)
def history (u : Input F) := ((previous u).2.2.2 (hub u)).2.2.2
def station (u : Input F) : Sail.Agenda F :=
  ((setup u).2.1.1,(setup u).2.1.2.1,(old u).1,(setup u).1.1.2.2.1,(setup u).2.1.2.2)

def ask (u : Input F) (M₀ : Mix.Shelf) : Warm.Pass F :=
  ((((station u,spot u),(setup u).2.2),(old u).2.1,M₀,G₀ u,(old u).2.2.1),
    boundary u,(previous u).2.1,history u)
def frame (u : Input F) := catalog (setup u).1 (stack u)
def start (u : Input F) := ask u (frame u)
def plan (u : Input F) (v : Warm.Aboard F) : Transit.Job F :=
  ((spot u,false,(setup u).1),v.1,stack u,v.2)
def retreat (u : Input F) (a : Warm.Pass F) (t : ℕ) : Transit.Job F :=
  ((spot u,true,(setup u).1),(a.1.2.2.1,G₀ u),stack u,t,(old u).2.2.2 (spot u))
def report (u : Input F) (v : Warm.Aboard F) : News.Job F :=
  (spot u,v.2.2,(old u).2.2.1)
def advance (C : Relay.Solver F) (δ : ℝ) (u : Input F) (v : Output F) (t : ℝ) :=
  1 ≤ t ∧ PriceList (setup u).1 (stack u) t ∧
  ∃ y, News.Cost (report u y) t ∧ v.1 = file (old u) (spot u) y.2.2 ∧
  (∃ w ≤ t, Warm.path C δ (start u) y w) ∧
    ∃ w ≤ t, Transit.run δ (plan u y) v.2 w
def undo (δ : ℝ) (u : Input F) (v : Output F) (t : ℝ) :=
  1 ≤ t ∧ PriceList (setup u).1 (stack u) t ∧ (boundary u:ℝ) ≤ t ∧ v.1 = old u ∧
  ∃ w ≤ t, Transit.run δ (retreat u (start u) (Warm.count (start u))) v.2 w

variable {I : Type} {T : I → ℝ}
set_option maxHeartbeats 800000 in
theorem paid_start (u : I → Input F) (b : Budget T)
    (w : ∀ i, PriceList (setup (u i)).1 (stack (u i)) (T i)) :
    Paid F u (start ∘ u) T := by
  have y := (show Fixed F (fun u : Input F => ((setup u).1,stack u)) by circuit).paid u b
  have a := y.seq (paid_catalog b w)
  exact ((Fixed.var.paid u b).pair a).thenFixed
    (show Fixed F (fun v : Input F × Mix.Shelf => ask v.1 v.2) by circuit) b

def save (x : (Input F × Warm.Aboard F) × Grid F) : Dossier F :=
  let v := old x.1.1
  let a := x.1.2.2.2
  let i := spot x.1.1
  (store v.1 i (a.2.1.1 i),a.2.1.2.1,x.2,store v.2.2.2 i a)

set_option maxHeartbeats 700000 in
theorem paid_advance (C : Relay.Solver F) (g : 0 < δ) :
    Bill F (advance (F:=F) C δ) := by
  apply Bill.uniform
  intro I u v T h
  have b : Budget T := fun i => (h i).1
  choose y w f a r using fun i => (h i).2.2
  choose s l z using a
  have p := (paid_start u b fun i => (h i).2.1).seq (((Warm.paid_path C g).paid z).mono l)
  have q := (Fixed.var.paid u b).pair p
  have k := q.thenFixed (show Fixed F (fun u : Input F × Warm.Aboard F =>
    report u.1 u.2) by circuit) b
  have d := (q.pair (k.seq (News.paid w))).thenFixed
    (show Fixed F (save (F:=F)) by circuit) b
  have t := q.thenFixed (show Fixed F (fun u : Input F × Warm.Aboard F =>
    plan u.1 u.2) by circuit) b
  choose c j m using r
  exact (d.congr fun i => (f i).symm).pair (t.seq (((Transit.paid g).paid m).mono j))

theorem paid_undo (g : 0 < δ) : Bill F (undo (F:=F) δ) := by
  apply Bill.uniform
  intro I u v T h
  have b : Budget T := fun i => (h i).1
  have p := paid_start u b fun i => (h i).2.1
  have q := p.seq (Warm.paid_count _ b fun i => (h i).2.2.1)
  have r := Fixed.var.paid (F:=F) u b
  have d := (r.pair (p.pair q)).thenFixed
    (show Fixed F (fun z : Input F × Warm.Pass F × ℕ => retreat z.1 z.2.1 z.2.2) by circuit) b
  choose c j m using fun i => (h i).2.2.2.2
  exact (r.snd.fst.congr fun i => (h i).2.2.2.1.symm).pair
    (d.seq (((Transit.paid g).paid m).mono j))
end Sweep
end NR15.Flag.Aux.Vessel.Win
