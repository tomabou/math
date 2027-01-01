import FastLDMI.Armed.Layer

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {G H : Charge V K} {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability

def dist (m : V → V) (x y : Store V K) (u : ℤ) (i j : V) :=
  if i = j ∨ m i = j then 0 else u + joint x i j - joint y i j

def gap (m : V → V) (J : Finset V) (x y : Store V K) (u : ℤ) :=
  ∑ i ∈ J, ∑ j ∈ J, dist m x y u i j

theorem dist_append (m : V → V) (x y z : Store V K) (u l : ℤ) (i j : V) :
    dist m x z (u+l) i j = dist m x y u i j + dist m y z l i j := by
  unfold dist; split <;> omega

theorem gap_append (m : V → V) (J : Finset V) (x y z : Store V K) (u l : ℤ) :
    gap m J x z (u+l) = gap m J x y u + gap m J y z l := by
  simp_rw [gap,dist_append m x y z u l,sum_add_distrib]

@[simp] theorem gap_zero (m : V → V) (J : Finset V) (x : Store V K) :
    gap m J x x 0 = 0 := by simp [gap,dist]

theorem dist_pos (g : Meter.Shift C x y u) (m : V → V) (a : i ∈ C) (b : j ∈ C) :
    0 ≤ dist m x y u i j := by
  have := g i a j b
  unfold dist; split <;> omega

theorem gap_pos (g : Meter.Shift C x y u) (m : V → V) (a : J ⊆ C) :
    0 ≤ gap m J x y u :=
  sum_nonneg fun _ b => sum_nonneg fun _ c => dist_pos g _ (a b) (a c)

variable [DecidableEq K]

theorem separated (z : Scene P C x L) (a : Hunt.Action x.m x.B x.q p f C d)
    (k : i ∈ C) (s : rename x d i ≠ rename x d j) :
    1 ≤ dist P.mate x (Grove.clean C P.mate x d 1) 1 i j := by
  have n : ¬ (i = j ∨ P.mate i = j) := by
    rintro (rfl|rfl)
    · exact s rfl
    exact s (coarser (z.change a) (z.multiple k).symm)
  rw [dist,if_neg n,Grove.clean,joint_trim,Grove.next,
    Meter.release_joint (Grove.Unit.interim z a)]
  have r : joint (Grove.layer C P.mate x d 1) i j = 0 :=
    if_neg s
  rw [r,sub_zero]
  exact le_add_of_nonneg_right (joint_nonneg ..)


end
end FastLDMI.Armed
