import FastLDMI.Audit.HalfAudit.Width
import FastLDMI.Window.Ship.Task

/-! # Individual trials and their masked table

The actual branch predicate is inspected before asking for a quote.
Only selected vertices require an endpoint lemma. This argument covers
every output width and time of the individual service. -/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
set_option maxRecDepth 3400

open Matrix Finset LDMI Sum
namespace FastLDMI.HalfAudit
open Polar Arbor Motion Gliding
open MM (Result)
open Arms.Dag (steps)
open Distance Numeric Numeric.Dispatch Gliding.Ferry
noncomputable section

variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [DecidableEq W] [Field K] {A : Mat (Axes T I) K} {α : I → ℤ}
    {B : Tree T W} {D : MatrixD (Axes T I) W}
    {P : Tier.Book (Axes T I) K} {L : Polar.Change (Axes T I) K}
    {x : Store (Axes T I) K} {F : Finset W}
    {X : Matrix (Axes T I) (Axes T I) K} {l θ : ℤ} {k n N : ℕ}
    {β : MM.Bank} {ε γ : ℝ} {y₀ : Numeric.Face T I K}
    {order : List W} {f : Tier.Install.Snapshot T I K} {z₀ : Zone}
    {data : LDMI.Check.Data T I} {h : ℤ → Result ℤ}

open Gliding.Shelf
variable [DecidableEq K] {w₀ : Axis W} {v₀ : Axis (Axes T I)} {w : W}
def sample (h : ℤ → Result ℤ) (w₀ : Axis W) (v₀ : Axis (Axes T I)) (β : MM.Bank)
    (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K)
    (t : Finset T) (q : W → Option ℕ) (w : W) :=
  let a := Ship.ask w₀ v₀ β B D x t w ((q w).getD 0)
  let d : Result ℕ := match a.value with
    | none => ⟨0,0⟩
    | some y => let r := h y.answer.1; ⟨r.value.toNat,r.cost⟩
  (⟨d.value,a.cost+(steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.add,
      .write,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.write,.jump]+d.cost)⟩ : Result ℕ)


theorem sample_exact (e : Exact h)
    (a : Flight.Fleet β ε γ) (p : w₀.len ≤ 2*N) (m : v₀.len+1 ≤ N)
    (all : ∀ i, i ∈ order) (v : Numeric.Valid A α B y₀)
    (q₀ : Start B D y₀.chart x X n)
    (z : Numeric.Query data B y₀ F true none) (j : w ∈ F) :
    let t := B.limit none order
    sample h w₀ v₀ β B D x y₀.chart.live t w =
      Ship.sample w₀ v₀ β B D x y₀.chart.live t w := by
  obtain ⟨r,c,_⟩ := Shelf.cap all z j
  have k := Ship.legal all z j (r:=r) (fun _ u => (Option.some.inj (c.symm.trans u)).le)
  obtain ⟨d,t,y,_⟩ := Ship.ask_ok a p m q₀ ((Ruler.independent z).2.1 j)
    (Shelf.nonempty q₀ z j rfl) k
  have k₀ := endpoint_exact e v y.solved.endpoint
  simp only [sample,Ship.sample,c,Option.getD_some,t,k₀]
  rfl

variable [Fintype W]

def individual (h : ℤ → Result ℤ) (w₀ : Axis W) (v₀ : Axis (Axes T I)) (β : MM.Bank)
    (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K)
    (t : Finset T) (F : Finset W) (q : W → Option ℕ) :=
  Cells.tab w₀ (Cells.ifHere F (sample h w₀ v₀ β B D x t q) 0)

theorem individual_exact (e : Exact h)
    (a : Flight.Fleet β ε γ) (p : w₀.len ≤ 2*N) (m : v₀.len+1 ≤ N)
    (all : ∀ i, i ∈ order) (v : Numeric.Valid A α B y₀)
    (q₀ : Start B D y₀.chart x X n)
    (z : Numeric.Query data B y₀ F true none) :
    let t := B.limit none order
    individual h w₀ v₀ β B D x y₀.chart.live F t =
      Ship.estimate w₀ v₀ β B D x y₀.chart.live F t := by
  dsimp only [individual,Ship.estimate]
  apply congrArg (Cells.tab w₀)
  funext i
  by_cases j : i ∈ F
  · simp only [Cells.ifHere,if_pos j,sample_exact e a p m all v q₀ z j]
  simp only [Cells.ifHere,if_neg j]

def individualQuote (h : ℤ → Result ℤ) (w₀ : Axis W) (v₀ : Axis (Axes T I)) (β : MM.Bank)
    (x : Ruler.Input T I K W) :=
  let c := x.1
  let p := individual h w₀ v₀ β c.tree c.grid c.live.snap.tree c.live.active c.chosen x.2
  (⟨p.value,p.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.write,.write,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .write,.write,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.write,.write,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.write,.write]⟩ : Result (W → ℕ))


theorem individual_iff (e : Exact h)
    (a : Flight.Fleet β ε γ) (p : w₀.len ≤ 2*N) (m : v₀.len+1 ≤ N)
    (all : ∀ i, i ∈ order) (v : Numeric.Valid A α B y₀)
    (q₀ : Global.Plain data.M B D y₀ f.tree)
    (z : Numeric.Query data B y₀ F true none) (out : W → ℕ) (cost : ℕ) :
    let u := (Global.scene B D (Tier.Panel.display y₀ f) α F,B.limit none order)
    Ship.individual w₀ v₀ β u out cost ↔
      Stations.task (fun x => Pulse.invoke (individualQuote h w₀ v₀ β x)) u out cost := by
  let u := (Global.scene B D (Tier.Panel.display y₀ f) α F,B.limit none order)
  obtain ⟨X,t⟩ := Ship.first v q₀ z
  have r : individualQuote h w₀ v₀ β u = Ship.quote w₀ v₀ β u := by
    have r₀ := individual_exact e a p m all v t z
    exact congrArg (fun j : Result (W → ℕ) => (⟨j.value,j.cost+64⟩ : Result (W → ℕ))) r₀
  change _ ↔ ((Pulse.invoke (individualQuote h w₀ v₀ β u)).val = out ∧
    (Pulse.invoke (individualQuote h w₀ v₀ β u)).time = cost)
  rw [r]
  rfl

end
end FastLDMI.HalfAudit
