import FastLDMI.Window.Cells.Branch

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

def work (v : Axis V) (C : Finset V) :=
  4000*(v.len+1)*C.card + 32*C.card^2

def Cheap (v : Axis V) (C : Finset V) (t : Result (Twig V K)) :=
  t.cost + 2000*(v.len+1) ≤ work v C

def Fits (v : Axis V) (C : Finset V) (m : V → V) (p : Block V K) :=
  ∀ h ∈ hubs C m, Cheap v (area C m h) (p (area C m h) h)

theorem sum_fits (u : Partition C m) (w : Fits v C m p) :
    (∑ h ∈ hubs C m, (p (area C m h) h).cost) + 2000*(v.len+1)*(hubs C m).card ≤
    4000*(v.len+1)*C.card + 32*(∑ h ∈ hubs C m, (area C m h).card^2) := by
  have a := sum_le_sum (s:=hubs C m) (fun h b => w h b)
  unfold Cheap work at a
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm (hubs C m).card,
    sum_add_distrib,←mul_sum,count u,←mul_sum] at a
  exact a

theorem layer_cheap (v : Axis V) (l : ℤ) (f : V → K)
    (t : Partition C b.m) (w : Fits v C b.m p)
    (d : 2 ≤ (hubs C b.m).card) :
    Cheap v C (layer v C l f b p) := by
  have a := layer_time v C l f b p t
  have h := sum_fits t w
  have k := Nat.mul_le_mul_left v.len d
  unfold Cheap work
  ring_nf at a h k ⊢
  omega

theorem tree_cheap (t : Partition C m) (w : Fits v C m p) :
    (tree v C m p).cost ≤ 4200*(v.len+1)*(C.card+1) := by
  have a := tree_time v C m p
  have h := sum_fits t w
  have d := square t
  have z := card_le_univ C
  rw [←v.length_eq] at z
  have k := Nat.mul_le_mul_left C.card z
  rw [←sq] at k
  ring_nf at a h k ⊢
  omega

theorem leaf_cheap (w : h ∈ C) (a : Result (Twig V K)) (t : a.cost ≤ 300*(v.len+1)) :
    Cheap v C a := by
  have b : 1 ≤ C.card := card_pos.mpr ⟨h,w⟩
  have y := Nat.mul_le_mul_left (4000*(v.len+1)) b
  unfold Cheap work
  omega

end Cells

end
end FastLDMI.Gliding
