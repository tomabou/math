import FastLDMI.Tier.Maximum.Program

/-! # The maximum physical solution is maximum in the original tight chart -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Maximum
open Polar Polar.Bundle Arbor DTree DTree.Root DTree.Online MM Arms.Dag
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {E : Matrix T T K} {F : Matrix T V K} {B : Matrix V V K}

variable {n N d M γ k m ℓ H₀ W : ℕ} {u : DTree.Registry g}
    {ε S T' C D R : ℝ} {g₀ : Kernels}



open Traverse Service Scaling Numeric Numeric.Dynamic Pulse Install Panel Tail

variable {A A' : Mat (Axes T I) K} {α : I → ℤ} {y y' : Face T I K}
    {f f' : Snapshot T I K} {w : Store (Axes T I) K} {q : Finset T}
    {X : Type} {Z : Numeric.Tree T X} {x x' : Memory T I K}
    {cfg : Solver T I K} {loc : Site T I K}
    {P : Tier.Book (Axes T I) K} {L : Polar.Change (Axes T I) K}

set_option synthInstance.maxSize 1000
variable [DecidableEq K]

theorem transfer (h : Actual A α y f) (v : Numeric.Valid A' α Z y)
    (s : Seat A f.saved y.chart.live y.chart.price (weight α y.marks) P f.tree.toBed L)
    (g : Largest s q) (z : Panel.Shift y q y') : y.Maximum y' := by
  obtain ⟨d,R,r,u⟩ := z
  refine ⟨R,q,d,r,⟨r.chosen,?_⟩,u⟩
  intro t e a
  obtain ⟨j,x⟩ := (s.model.equality (h.exact.change v) h.projects a.1.1).mp ⟨e,a⟩
  exact g.2 t j a.1.1 x

structure Solved (A : Mat (Axes T I) K) (α : I → ℤ) (y : Face T I K)
    (f : Install.Snapshot T I K) (x : Memory T I K) : Prop where
  state : ∃ y', Mounted A α y' x ∧ y.Maximum y'
  clean : Clean x.snap
  location : Location f.tree x.snap.tree
  normal : ∀ a, Normal a x.snap.bank All x.snap.tree
  shift : Meter.Shift univ f.tree x.snap.tree 0

theorem Solved.ordinary (a : Solved A α y f x) (v : Numeric.Valid A' α Z y)
    (d : Mounted A α y' x) (o : y.Maximum y') :
    Ordinary y' x.snap.tree ∧ y'.origin = x.snap.saved.saved ∧
      ∀ m, Normal m .empty All x.snap.tree := by
  obtain ⟨_,_,_,q,_,rfl⟩ := o
  exact ⟨d.2.finish a.clean (v.pivot q),d.2.origin a.clean,
    fun m => Lower.exposed (a.normal m) a.clean⟩

theorem result (h : Actual A α y f) (v : Numeric.Valid A' α Z y)
    (s : Seat A f.saved y.chart.live y.chart.price (weight α y.marks) P f.tree.toBed L)
    (e : Result M s (q,f')) : Solved A α y f (Panel.next (display y f) q f') := by
  obtain ⟨y',u,x⟩ := Panel.pivot v h e.effect e.maximum.1
  rw [u.shown]
  exact ⟨⟨_,⟨rfl,x⟩,transfer h v s e.maximum u⟩,e.effect.empty rfl,
    e.location,e.normal,e.shift⟩

end
end FastLDMI.Tier.Maximum
