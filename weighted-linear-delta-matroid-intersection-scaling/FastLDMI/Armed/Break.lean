import FastLDMI.Armed.Join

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
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}

theorem grouped {R : Type} [AddCommMonoid R] (z : Sane C m)
    (D : Finset V) (g : V → R) :
    ∑ i ∈ C ∩ D, g i = ∑ h ∈ sons C m, ∑ i ∈ part C m h ∩ D, g i := by
  rw [← sum_fiberwise_of_maps_to (s:=C ∩ D) (t:=sons C m) (g:=m)
    (fun _ r => z.root _ (mem_inter.mp r).1)]
  apply sum_congr rfl
  intro h _
  have u : (C ∩ D).filter (fun i => m i = h) = part C m h ∩ D := by
    ext; simp only [mem_filter,mem_part,mem_inter]; tauto
  rw [u]

theorem gap_low (v : Children n P Q C x L F Z) (m : V → V) (D : Finset V) :
    gap m (C ∩ D) x (start C x F) 0 =
      ∑ i ∈ sons C x.m, gap m (part C x.m i ∩ D) (tree i x.q (x.nodes i)) (F i).out 0 := by
  unfold gap
  rw [grouped (Sane.of_surface v.old.toSurface) D]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro i a
  have r := (mem_inter.mp a).1
  rw [← sum_subset (s₁:=part C x.m h ∩ D) (inter_subset_inter (smaller ..) (Subset.refl _))
    (by
      intro j w b
      obtain ⟨c,g⟩ := mem_inter.mp w
      apply dist_low_zero v _ (mem_part.mp r).1 c
      intro k
      exact b (mem_inter.mpr ⟨mem_part.mpr ⟨c,k.symm.trans (mem_part.mp r).2⟩,g⟩))]
  exact sum_congr rfl fun j b => by
    have w := (mem_inter.mp b).1
    rw [dist,dist,joint_low r w,joint_start v r w]

theorem gap_up (a : Branch P (inside C) h q L l f x.toBed M) (m : V → V)
    (J : Finset V) (y : Store V K) :
    gap m J (tree h q (.fork l f x.toBed x.nodes)) y 0 = gap m J x y l := by
  unfold gap
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have g : joint (tree h q (.fork l f x.toBed x.nodes)) i j = joint x i j + l :=
    crown_joint a i j
  rw [dist,dist,g,zero_add,add_comm (joint x i j)]

theorem telescope (a : Branch P (inside C) h q L l f x.toBed M)
    (v : Children n P Q C x M F Z) (m : V → V) (D : Finset V) (y : Store V K) :
    gap m (C ∩ D) (tree h q (.fork l f x.toBed x.nodes)) y 0 =
      (∑ i ∈ sons C x.m, gap m (part C x.m i ∩ D) (tree i x.q (x.nodes i)) (F i).out 0)
        + gap m (C ∩ D) (start C x F) y l := by
  rw [gap_up a,← gap_low v,← gap_append,zero_add]


end
end FastLDMI.Armed
