import FastLDMI.Window.Cells.Read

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

abbrev Block (V K : Type) := Finset V → V → Result (Twig V K)
variable {p : Block V K}

def grow (v : Axis V) (C : Finset V) (m : V → V) (p : Block V K) (h : V) :=
  let d := child v C m h
  let a := p d.value h
  (⟨a.value,d.cost+a.cost+steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .write,.write]⟩ : Result (Twig V K))

def tree (v : Axis V) (C : Finset V) (m : V → V) (p : Block V K) :=
  let d := heads v C m
  let a := tab v (ifHere d.value (grow v C m p) .point)
  (⟨a.value,d.cost+a.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.write,.write]⟩ : Result (V → Twig V K))

theorem tree_at (v : Axis V) (p : Block V K) (w : h ∈ hubs C m) :
    (tree v C m p).value h = (p (area C m h) h).value := by
  simp only [tree,heads_val,tab_at,ifHere_eq _ _ _ _ w,grow,child_val]

theorem tree_time (v : Axis V) (C : Finset V) (m : V → V) (p : Block V K) :
    (tree v C m p).cost ≤
      100*(v.len+1)*(1+(hubs C m).card) + ∑ h ∈ hubs C m, (p (area C m h) h).cost := by
  have w (h : V) : (grow v C m p h).cost ≤
      (4+15*v.len+32)+(p (area C m h) h).cost := by
    change (child v C m h).cost + (p (child v C m h).value h).cost + 32 ≤ _
    rw [child_val];have := child_cost v C m h;omega
  have a := sum_le_sum (s:=hubs C m) fun i _ => w i
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at a
  have b := heads_cost v C m
  simp only [tree,heads_val,tab_if]
  change (heads v C m).cost+(4+10*v.len+_)+16 ≤ _
  ring_nf at a ⊢
  omega

def layer (v : Axis V) (C : Finset V) (l : ℤ) (f : V → K) (b : Bed V K)
    (p : Block V K) : Result (Twig V K) :=
  let r := vector v f
  let m := vector v b.m
  let q := vector v b.q
  let s := cross v C m.value b.B
  let a := tree v C m.value p
  ⟨.fork l r.value ⟨m.value,q.value,s.value⟩ a.value,
    r.cost+m.cost+q.cost+s.cost+a.cost+steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .write,.write,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.write,.write]⟩

def freshBed (v : Axis V) (C : Finset V) (b : Bed V K) : Bed V K :=
  ⟨b.m,b.q,(cross v C b.m b.B).value⟩

theorem layer_val (v : Axis V) (C : Finset V) (l : ℤ) (f : V → K) (b : Bed V K)
    (p : Block V K) :
    (layer v C l f b p).value =
      .fork l f (freshBed v C b) (tree v C b.m p).value := rfl

theorem layer_time (v : Axis V) (C : Finset V) (l : ℤ) (f : V → K) (b : Bed V K)
    (p : Block V K) (u : Partition C b.m) :
    (layer v C l f b p).cost + 32*(∑ h ∈ hubs C b.m, (area C b.m h).card^2) ≤
      400*(v.len+1)*(1+(hubs C b.m).card) + 32*C.card^2 +
        ∑ h ∈ hubs C b.m, (p (area C b.m h) h).cost := by
  change (vector v f).cost + (vector v b.m).cost + (vector v b.q).cost +
    (cross v C b.m b.B).cost + (tree v C b.m p).cost + 64 + _ ≤ _
  have a₀ := cross_time v u b.B
  have a₁ := tree_time v C b.m p
  have a₂ := vector_cost v f
  have a₃ := vector_cost v b.m
  have a₄ := vector_cost v b.q
  ring_nf at a₀ a₁ ⊢
  omega

end Cells

end
end FastLDMI.Gliding
