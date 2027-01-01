import FastLDMI.ClosedCapsule.Motion
import FastLDMI.Window.Ship.Task

/-! A packet holds the local program and a store. Both are the direct return of the epoch on the box axis. The old packet exists only as an interpretation. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [Fintype V] [DecidableEq V] [DecidableEq T] [DecidableEq W]
  [Field K] [DecidableEq K]

structure Packet (V K : Type) where
  area : Finset V
  box : Boxes.Box V
  answer : Return (Fin box.n) K

def expose (β : MM.Bank) (p : Packet V K) : Ship.Packet V K :=
  ⟨p.area,p.box,result p.box.ax β p.answer⟩

def launch (v : Axis V) (β : MM.Bank) (B : Numeric.Tree T W) (w : W)
    (e : V → Axes T I) (g : Axes T I → V) (x : Store (Axes T I) K)
    (t : Finset T) (u : ℤ) : MM.Result (Return V K) :=
  let y := Cells.install v (Recode.view e g x)
  let s := Ship.tickets v e B w t
  let p := Cells.vector v (g ∘ mate ∘ e)
  let r := Cells.vector v (fun _ => (none : Option V))
  let a := Stations.elements v
  let q := Ship.warm v p.value s.value y.value u
  let z := travel v β p.value r.value a.val s.value 0 u q.value
  ⟨z.value,y.cost+s.cost+p.cost+r.cost+a.time+q.cost+z.cost+96⟩

theorem launch_eq (v : Axis V) (β : MM.Bank) (B : Numeric.Tree T W) (w : W)
    (e : V → Axes T I) (g : Axes T I → V) (x : Store (Axes T I) K)
    (t : Finset T) (u : ℤ) :
    interpret (result v β) (launch v β B w e g x t u) = Ship.launch v β B w e g x t u := by
  rw [Ship.launch,← travel_eq]
  rfl

variable [DecidableEq I]

def ask (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank) (B : Numeric.Tree T W)
    (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K) (t : Finset T)
    (w : W) (r : ℕ) : MM.Result (Option (Packet (Axes T I) K)) :=
  let c := Boxes.sector a v B D w
  let b := Boxes.form v c.val
  match b.value with
  | none => ⟨none,c.time+b.cost+4⟩
  | some k =>
    let z := launch k.ax β B w k.out k.into x t (2*r)
    ⟨some ⟨c.val,k,z.value⟩,c.time+b.cost+z.cost+64⟩

theorem ask_eq (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank) (B : Numeric.Tree T W)
    (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K) (t : Finset T)
    (w : W) (r : ℕ) :
    interpret (Option.map (expose β)) (ask a v β B D x t w r) =
      Ship.ask a v β B D x t w r := by
  simp only [Ship.ask,ask,← launch_eq]
  cases (Boxes.form v (Boxes.sector a v B D w).val).value <;> rfl

end
end FastLDMI.ClosedCapsule

/-! The individual trial inspects the amount alone. Neither returning the packet nor extracting this amount replays the saved program. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq T] [DecidableEq I] [DecidableEq W] [Field K] [DecidableEq K]

def sample (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank) (B : Numeric.Tree T W)
    (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K) (t : Finset T)
    (q : W → Option ℕ) (w : W) : MM.Result ℕ :=
  let p := ask a v β B D x t w ((q w).getD 0)
  let d := match p.value with
    | none => 0
    | some y => (y.answer.1 / 2).toNat
  ⟨d,p.cost+64⟩

theorem sample_eq (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank) (B : Numeric.Tree T W)
    (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K) (t : Finset T)
    (q : W → Option ℕ) (w : W) :
    sample a v β B D x t q w = Ship.sample a v β B D x t q w := by
  simp only [sample,Ship.sample,← ask_eq,interpret]
  cases (ask a v β B D x t w ((q w).getD 0)).value <;> rfl

def quote (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Ruler.Input T I K W) : MM.Result (W → ℕ) :=
  let c := x.1
  let f := sample a v β c.tree c.grid c.live.snap.tree c.live.active x.2
  let r := Cells.tab a (Cells.ifHere c.chosen f 0)
  ⟨r.value,r.cost+64⟩

theorem quote_eq (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Ruler.Input T I K W) :
    quote a v β x = Ship.quote a v β x := by
  simp only [quote,funext (sample_eq a v β x.1.tree x.1.grid x.1.live.snap.tree
    x.1.live.active x.2)]
  rfl

theorem individual_eq (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank) :
    Stations.task (fun x : Ruler.Input T I K W => Pulse.invoke (quote a v β x)) =
      Ship.individual a v β := by
  simp only [quote_eq]
  rfl

end
end FastLDMI.ClosedCapsule

/-! The stored object at each site is a packet of data. Interpreting the array pointwise is used only for the proof relating it to the original book. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq T] [DecidableEq I] [DecidableEq W] [Field K] [DecidableEq K]

abbrev Jobs (T I K W : Type) := W → Option (Packet (Axes T I) K)

def exposeAll (β : MM.Bank) (r : Jobs T I K W) :
    W → Option (Ship.Packet (Axes T I) K) :=
  fun i => (r i).map (expose β)

omit [DecidableEq T] [DecidableEq I] [DecidableEq W] [Field K] [DecidableEq K] in
theorem tabulate {A B : Type} (v : Axis W) (g : A → B) (f : W → MM.Result A) :
    interpret (fun y i => g (y i)) (Cells.tab v f) =
      Cells.tab v (fun i => interpret g (f i)) := rfl

omit [DecidableEq T] [DecidableEq I] [Field K] [DecidableEq K] in
theorem selected {A B : Type} (F : Finset W) (g : A → B) (f : W → MM.Result A)
    (x : A) (i : W) :
    interpret g (Cells.ifHere F f x i) = Cells.ifHere F (fun j => interpret g (f j)) (g x) i := by
  by_cases h : i ∈ F <;> simp only [Cells.ifHere,h,↓reduceIte] <;> rfl

def book (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank) (B : Numeric.Tree T W)
    (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K) (t : Finset T)
    (F : Finset W) (σ : W → ℕ) : MM.Result (Jobs T I K W) :=
  Cells.tab a (Cells.ifHere F (fun i => ask a v β B D x t i (σ i)) none)

theorem book_eq (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank) (B : Numeric.Tree T W)
    (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K) (t : Finset T)
    (F : Finset W) (σ : W → ℕ) :
    interpret (exposeAll β) (book a v β B D x t F σ) =
      Convoy.book a v β B D x t F σ := by
  change interpret (fun y i => Option.map (expose β) (y i)) (Cells.tab a _) = _
  rw [tabulate]
  simp only [selected,ask_eq]
  rfl

end
end FastLDMI.ClosedCapsule
