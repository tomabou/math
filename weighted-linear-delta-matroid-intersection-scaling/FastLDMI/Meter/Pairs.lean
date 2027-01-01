import FastLDMI.Meter.Minor

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Meter
open Arbor Polar Motion Isle Stability
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

open Hunt.Code
variable {B : ℕ} {D : Finset V}

def volume (C : Finset V) (x : Store V K) (i : V) := ∑ j ∈ C, joint x i j

def apart (C : Finset V) (x : Store V K) (i : V) : ℤ :=
  ∑ j ∈ C, if x.m i ≠ x.m j then 1 else 0

def loss (C : Finset V) (x y : Store V K) (u : ℤ) (i : V) :=
  volume C x i + (C.card:ℤ)*u - volume C y i

theorem loss_eq (C : Finset V) (x y : Store V K) (u : ℤ) (i : V) :
    loss C x y u i = ∑ j ∈ C, (joint x i j + u - joint y i j) := by
  simp [loss,volume,sum_add_distrib,sum_sub_distrib]

theorem loss_nonneg (z : Shift C x y u) (v : i ∈ C) : 0 ≤ loss C x y u i := by
  rw [loss_eq]
  exact sum_nonneg fun j e => sub_nonneg.mpr (z i v j e)

theorem loss_apart (s : 0 < u) (z : Shift C x y u) (v : i ∈ C) :
    apart C y i ≤ loss C x y u i := by
  rw [loss_eq]
  apply sum_le_sum
  intro j e
  split
  · rename_i h
    rw [show joint y i j = 0 from if_neg h]
    have := joint_nonneg x i j
    omega
  exact sub_nonneg.mpr (z i v j e)

theorem pair_count (C : Finset V) (x : Store V K) :
    (pairs x.m C : ℤ) = ∑ i ∈ C, apart C x i := by
  simp [pairs,apart]

theorem volume_lift (w : Lift C x y u) (r : i ∈ C) :
    volume C y i = volume C x i + (C.card:ℤ)*u := by
  unfold volume
  rw [sum_congr (s₁:=C) (s₂:=C) rfl (w _ r)]
  simp [sum_add_distrib]

theorem volume_scope (s : C ⊆ D) (w : ∀ j ∈ C, joint x i j = joint y i j)
    (v : ∀ j ∈ D, j ∉ C → joint y i j = 0) :
    volume C x i = volume D y i :=
  (sum_congr rfl w).trans (sum_subset s v)


end
end FastLDMI.Meter
