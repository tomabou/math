import FastLDMI.Armed.Trace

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

theorem label (x : Store V K) (F : V → Answer V K) (s : i ∈ C) :
    (start C x F).m i = unionM x.m F i := if_pos s

theorem start_label (x : Store V K) (F : V → Answer V K) (s : i ∈ part C x.m h) :
    (start C x F).m i = (F h).out.m i := by
  obtain ⟨b,r⟩ := mem_part.mp s
  rw [label x F b,unionM,r]

theorem start_node (x : Store V K) (F : V → Answer V K) (s : i ∈ part C x.m h) :
    (start C x F).nodes i = (F h).out.nodes i := by
  obtain ⟨b,r⟩ := mem_part.mp s
  simp [start,expand,b,joined,r]

theorem start_total (v : Children n P Q C x L F Z) (G : Charge V K) :
    total G C (start C x F) = ∑ i ∈ sons C x.m, total G (part C x.m i) (F i).out := by
  have e : ∀ i ∈ C, ∀ j ∈ C, (start C x F).m i = (start C x F).m j → x.m i = x.m j := by
    intro i a j b
    rw [label _ _ a,label _ _ b]
    exact v.refines a b
  rw [regroup G (Sane.of_surface v.old.toSurface) e]
  exact sum_congr rfl fun i _ => congr_total G (fun _ a => start_label x F a)
    (fun _ p => start_node x F (mem_sons.mp p).1)

theorem joint_low (s : i ∈ part C x.m h) (r : j ∈ part C x.m h) :
    joint x i j = joint (tree h x.q (x.nodes h)) i j := by
  simp only [joint,(mem_part.mp s).2,(mem_part.mp r).2,tree,if_true]

theorem joint_start (v : Children n P Q C x L F Z)
    (s : i ∈ part C x.m h) (r : j ∈ part C x.m h) :
    joint (start C x F) i j = joint (F h).out i j := by
  have w := v.where_mem (mem_part.mp s).1
  unfold unionM at w
  rw [(mem_part.mp s).2] at w
  rw [joint,start_label _ _ s,start_label _ _ r,start_node _ _ w,joint]

theorem dist_low_zero (v : Children n P Q C x L F Z) (m : V → V)
    (s : i ∈ C) (r : j ∈ C) (d : x.m i ≠ x.m j) :
    dist m x (start C x F) 0 i j = 0 := by
  have w : (start C x F).m i ≠ (start C x F).m j := by
    rw [label _ _ s,label _ _ r]
    exact fun g => d (v.refines s r g)
  simp only [dist,joint,if_neg d,if_neg w,zero_add,sub_zero,ite_self]


end
end FastLDMI.Armed
