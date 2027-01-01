import FastLDMI.Window.Cells.Shape

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Cells
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
open Recode
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K] {v : Axis V}
  {C D H : Finset V} {m : V → V} {h i j : V}
  {P : Arbor.Input V K} {x y : Store V K} {a : V → Twig V K}
  {L M A B R J : Matrix V V K} {b : Bed V K} {t : Twig V K}
  {k n N : ℕ} {f : V → K} {l : ℤ} {q : V → ℤ}


variable {p : Block V K}

def copyAll (v : Axis V) (k : ℕ) (a : V → Twig V K) : Block V K :=
  fun D i => node v k D (a i)

theorem center (g : Cell P C h q L n t) : h ∈ C := by
  cases g.real with
  | point w => exact w.member
  | pair w => exact w.hub
  | fork w => exact w.center

theorem children (h₀ : h ∈ hubs C m)
    (y : ∀ i, i ∈ C → Arbor.Real P (region (· ∈ C) m (m i)) (m i) q L (a (m i)))
    (z : ∀ i, i ∈ C → Tier.Clipped n .empty (region (· ∈ C) m (m i)) (m i) (a (m i))) :
    Cell P (area C m h) h q L n (a h) := by
  obtain ⟨u,p⟩ := mem_filter.mp h₀
  have x := y _ u
  have w := z _ u
  rw [p,←same_area] at x w
  exact ⟨x,w⟩

theorem node_ok (v : Axis V) (g : Cell P C h q L n t) (b₀ : C.card ≤ k) :
    Cell P C h q L n (node v k C t).value ∧ Cheap v C (node v k C t) := by
  induction k generalizing C h q L t with
  | zero =>
    have y := Finset.card_pos.mpr ⟨_,center g⟩
    omega
  | succ k ih =>
    obtain ⟨a,z⟩ := g
    cases a with
    | point w =>
      rw [node]
      exact ⟨⟨.point w,.point⟩,leaf_cheap w.member _ (by change 6 ≤ _;omega)⟩
    | pair w =>
      rw [node]
      obtain ⟨p,x,b⟩ := onPair_ok (n:=n) v w
      exact ⟨⟨p,x⟩,leaf_cheap w.hub _ b⟩
    | @fork C h q L l f b M a u y =>
      cases z with
      | held g _ _ => cases (show none = some h from g h u.center)
      | fork _ r kids =>
        have c := roots u.low
        have d := lower c u.center u.split
        have e (i) (p : i ∈ hubs C b.m) :=
          ih (children p y kids) (Nat.le_of_lt_succ ((strict d p).trans_le b₀))
        rw [node]
        exact ⟨layer_ok v u r (fun i p => (e i p).1),
          layer_cheap v _ _ c (fun i p => (e i p).2) d⟩

def forest (v : Axis V) (C : Finset V) (x : Store V K) :=
  let p := tree v C x.m (copyAll v v.len x.nodes)
  (⟨⟨x.toBed,p.value⟩,p.cost+steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .write,.write]⟩ :
    Result (Store V K))

theorem forest_ok (v : Axis V) (u : Recode.Ready P (· ∈ C) n x L) :
    Recode.Ready P (· ∈ C) n (forest v C x).value L ∧
    (forest v C x).cost ≤ 4300*(v.len+1)*(C.card+1) := by
  have z := roots u.forest.toSurface
  have le (i : V) : (area C x.m i).card ≤ v.len := by rw [v.length_eq];exact card_le_univ _
  have e (i) (q : i ∈ hubs C x.m) :=
    node_ok v (children q u.forest.stored u.normal) (le i)
  have y : ValidKids P C x.m x.q L n (copyAll v v.len x.nodes) :=
    fun i h => (e i h).1
  have p : Fits v C x.m (copyAll v v.len x.nodes) := fun i h => (e i h).2
  refine ⟨⟨⟨u.forest.toSurface,fun i h => (child_here v z y h).1⟩,
    fun i h => (child_here v z y h).2⟩,?_⟩
  change (tree v C x.m (copyAll v v.len x.nodes)).cost + 32 ≤ _
  have w := tree_cheap z p
  ring_nf at w ⊢
  omega

end Cells

end
end FastLDMI.Gliding
