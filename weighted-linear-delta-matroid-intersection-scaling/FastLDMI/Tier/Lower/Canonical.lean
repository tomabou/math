import FastLDMI.Tier.Lower.Base

/-! # Proof-only interpretation of physical states -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Lower
open Polar Arbor Numeric Scaling Traverse Pulse Install Numeric.Dynamic Service Panel Tail
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {A A' : Mat (Axes T I) K} {f g : Snapshot T I K} {u : Store (Axes T I) K}
  {x x' : Memory T I K} {z : Zone}
  {m n M R D N L γ u₀ κ ρ a b : ℕ}
  {cfg : Solver T I K} {π : Pricer T I K} {loc : Site T I K}


/-- The fully exposed case has a unique mathematical interpretation.
Pending memberships inside an unopened packet do not need to be unique. -/
theorem clean_unique (h : Clean x.snap) (d : Mounted A α y x) (e : Mounted A α y' x)
    (v : Numeric.Valid A' α B y) (v' : Numeric.Valid A' α B y') :
    y = y' := by
  have o := (d.2.origin h).trans (e.2.origin h).symm
  have l : y.chart.live = y'.chart.live := congrArg Memory.active (d.1.symm.trans e.1)
  have p : y.chart.price = y'.chart.price := congrArg Memory.price (d.1.symm.trans e.1)
  have u : y.marks = y'.marks := congrArg Memory.marks (d.1.symm.trans e.1)
  have t := d.2.exact.2
  rw [o,l] at t
  have q := Tier.pivot_unique t d.2.exact.1 v.origin.1 e.2.exact.2
  have w : y.chart.fee = y'.chart.fee := by
    rw [v.signs,v'.signs,o,u]
  rcases y with ⟨⟨_,_,_,_⟩,_,_⟩
  rcases y' with ⟨⟨_,_,_,_⟩,_,_⟩
  simp only at o l p u q w
  cases o; cases l; cases p; cases u; cases q; cases w; rfl

/-- A label is used only in predicates, never to control a program. -/
structure Labeled (T I K : Type) where
  mem : Memory T I K
  label : Face T I K

def annotate (A : Mat (Axes T I) K) (α : I → ℤ) (y : Face T I K)
    (post : Face T I K → Prop) (x : Memory T I K) : Labeled T I K := by
  classical
  exact ⟨x, if h : ∃ y', Mounted A α y' x ∧ post y' then Classical.choose h else y⟩

theorem annotate_mem (A : Mat (Axes T I) K) (α : I → ℤ) (y : Face T I K)
    (post : Face T I K → Prop) (x : Memory T I K) :
    (annotate A α y post x).mem = x := rfl

theorem annotate_ok (y : Face T I K) {post : Face T I K → Prop}
    (h : ∃ y', Mounted A α y' x ∧ post y') :
    Mounted A α (annotate A α y post x).label x ∧ post (annotate A α y post x).label := by
  rw [annotate,dif_pos h]
  exact Classical.choose_spec h

/-- No program operating on physical memory needs access to labels.
This graph connects a single execution on raw data to a labeled result. -/
def attach (A : Mat (Axes T I) K) (α : I → ℤ)
    (post : Face T I K → Face T I K → Prop)
    (run : Scaling.Task (Memory T I K) (Memory T I K)) :
    Scaling.Task (Labeled T I K) (Labeled T I K) :=
  fun x y t => run x.mem y.mem t ∧ y = annotate A α x.label (post x.label) y.mem

theorem attach_det (A : Mat (Axes T I) K) (α : I → ℤ)
    (post : Face T I K → Face T I K → Prop)
    {run : Scaling.Task (Memory T I K) (Memory T I K)}
    (det : Scaling.Task.Deterministic run) :
    Scaling.Task.Deterministic (attach A α post run) := by
  intro x y z u v d e
  obtain ⟨m,t⟩ := det d.1 e.1
  exact ⟨d.2.trans ((congrArg (annotate A α x.label (post x.label)) m).trans e.2.symm),t⟩

end
end FastLDMI.Tier.Lower
