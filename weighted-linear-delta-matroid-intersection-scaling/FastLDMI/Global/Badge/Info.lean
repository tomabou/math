import FastLDMI.Global.Finder.Saturated
import FastLDMI.Global.Finder.Batch
import FastLDMI.Global.Press.Fast
import FastLDMI.Global.Tape.Pivot
import FastLDMI.Global.Relabel.Correct

/-! # Physical representatives on a component and their compact flags -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Badge
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}

/-- Semantic data of an exposed collection of solved components.  The
full matrices and support expansion are mathematical witnesses. -/
structure Info (V K : Type) where
  price : V → ℤ
  height : V → ℕ
  output : V → Finset V
  physical : Matrix V V K
  transform : Matrix V V K
  grade : Matrix V V K

def Info.read (X : Info V K) (e : U → V) : Record U K where
  indices := univ
  height := X.height ∘ e
  vector := X.grade.submatrix e e
  pick i := univ.filter fun j => e j ∈ X.output (e i)

def Contained (C : V → Prop) (X : Info V K) : Prop :=
  ∀ i, C i → ∀ j, ¬C j →
    j ∉ X.output i ∧ X.physical i j = 0 ∧ X.transform i j = 0 ∧ X.grade i j = 0

structure Filled (C : V → Prop) (h : V) (q : V → ℤ) (L : Matrix V V K)
    (X : Info V K) : Prop where
  supported : Contained C X
  distinct : ∀ i j, C i → C j → X.height i = X.height j → i = j
  center : X.price h = q h
  factors : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    X.transform.submatrix e e = X.physical.submatrix e e * (L.submatrix e e)ᵀ
  grading : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    Shadow.Rows (X.price ∘ e) (q ∘ e) (X.transform.submatrix e e) (X.grade.submatrix e e)

structure Solved (P : Input V K) (C : V → Prop) (h : V) (q : V → ℤ) (L : Matrix V V K)
    (X : Info V K) : Prop extends Filled C h q L X where
  correct : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    ∀ k, e k = h → ∃ w : Board k (X.read e), w.exact (P.tile e q L) (· ⊆ univ)

def Ready (P : Input V K) (C : V → Prop) (x : Bed V K) (L : Matrix V V K)
    (X : Info V K) : Prop :=
  ∀ i, C i → Solved P (region C x.m (x.m i)) (x.m i) x.q L X

variable {X : Info V K}

theorem Ready.named (d : Ready P C x L X) (s : Span C e) (j : Names (x.m ∘ e)) :
    Solved P (region C x.m j.val) j.val x.q L X := by
  obtain ⟨i,_,z⟩ := mem_image.mp j.property
  rw [← z]
  exact d _ (s.mem i)

theorem Ready.blocks (d : Ready P C x L X) (a : C i) (b : x.m i ≠ x.m j) :
    j ∉ X.output i ∧ X.physical i j = 0 ∧ X.transform i j = 0 ∧ X.grade i j = 0 :=
  (d i a).supported i ⟨a,rfl⟩ j (fun u => b u.2.symm)

end
end FastLDMI.Global.Badge
