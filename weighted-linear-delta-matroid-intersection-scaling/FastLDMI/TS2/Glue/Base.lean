import FastLDMI.Global.Badge.Duo

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Glue

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

/-- The nonzero heights of a tied panel may repeat. Every paid level
must come from a distinct axis of the realized support. -/
def Cheap (u : Record U K) : Prop := ∀ i ∈ u.indices, u.height i ≤ (u.pick i).card

/-- Component obligations, independent of the order in which the axes
of the component are enumerated. -/
structure Done (P : Input V K) (C : V → Prop) (h : V) (q : V → ℤ) (L : Matrix V V K)
    (X : Info V K) : Prop where
  supported : Contained C X
  cheap : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e → Cheap (X.read e)
  correct : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    ∀ k, e k = h → ∃ p : Board k (X.read e), p.exact (P.tile e q L) (· ⊆ univ)

def Open (P : Input V K) (C : V → Prop) (x : Bed V K) (L : Matrix V V K)
    (X : Info V K) :=
  ∀ i, C i → Done P (region C x.m (x.m i)) (x.m i) x.q L X

theorem Open.named (d : Open P C x L X) (s : Span C e) (j : Names (x.m ∘ e)) :
    Done P (region C x.m j.val) j.val x.q L X := by
  obtain ⟨i,_,z⟩ := mem_image.mp j.property
  rw [← z]
  exact d _ (s.mem i)

theorem Open.blocks (d : Open P C x L X) (a : C i) (b : x.m i ≠ x.m j) :
    j ∉ X.output i ∧ X.physical i j = 0 ∧ X.transform i j = 0 ∧ X.grade i j = 0 :=
  (d i a).supported i ⟨a,rfl⟩ j (fun u => b u.2.symm)

end Glue

end
end FastLDMI.TS2
