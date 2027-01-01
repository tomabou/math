import FastLDMI.Armed.Bill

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

variable [DecidableEq K]

theorem integral (w : Scope n B P Q C D h q L τ)
    (g : Marked P D (inside C) h q L τ) (s : Solved n P Q C h q L τ z M)
    (a : History n B P Q D C h q L τ z M) (t : ℕ) (r : (C ∩ D).Nonempty) :
    bill (whole t (C ∩ D)) C h τ z ≤ price B t C := by
  cases a with
  | idle v =>
    obtain ⟨i,p⟩ := r
    exact (v _ (mem_inter.mp p).1 (mem_inter.mp p).2).elim
  | leaf e =>
    simp only [bill,rest,tree_total _ w.root,tally,add_zero]
    exact price_pos ..
  | fork =>
    have k := old_whole w g r t
    have e := new_whole w g r s t
    unfold bill price
    omega

theorem collect (v : Children n P Q C x M F Z) (r : (C ∩ D).Nonempty)
    (t B : ℕ) (G : Charge V K)
    (w : ∀ i ∈ sons C x.m, bill G (part C x.m i) i (x.nodes i) (F i) ≤
      price B t (part C x.m i) * (credit (part C x.m i ∩ D) +
        extra (C ∩ D) 1 (part C x.m i ∩ D)) +
      (t:ℤ)*gap P.mate (part C x.m i ∩ D) (tree i x.q (x.nodes i)) (F i).out 0) :
    total G C x + total G C (start C x F) ≤
      price B t C * credit (C ∩ D) + (t:ℤ)*gap P.mate (C ∩ D) x (start C x F) 0 := by
  have k := sum_le_sum w
  rw [sum_add_distrib,← mul_sum,← gap_low v] at k
  rw [start_total v,total,← sum_add_distrib]
  exact k.trans (add_le_add_left (funds (Sane.of_surface v.old.toSurface) r B t) _)

theorem add_walk (v : Children n P Q C x M F Z) (r : (C ∩ D).Nonempty)
    (a : Branch P (inside C) h q L l f x.toBed M)
    {o : Leap.Report V K} (walk : Leap.Trace Q C h (start C x F)
      (diagonal C (blockMap x.m Z)) (x.q h) (trial C x.m F f) l o N)
    (t : ℕ) (G : Charge V K) (R : Rule C (C ∩ D) t G)
    (g : total G C x + total G C (start C x F) ≤
      u + (t:ℤ)*gap P.mate (C ∩ D) x (start C x F) 0) :
    bill G C h (.fork l f x.toBed x.nodes) (Small.complete C x F h f o) ≤
      u + (t:ℤ)*gap P.mate (C ∩ D) (tree h q (.fork l f x.toBed x.nodes)) o.store 0 := by
  have b := trace R inter_subset_left walk
  rw [v.raise.same] at b
  have d := R.upper C (Subset.refl _) h f
  rw [extra_zero t inter_subset_left] at d
  rw [bill,tally,gap_up a,show l = 0+l from (zero_add _).symm,
    gap_append _ _ x (start C x F) o.store 0 l,mul_add]
  change G C h f + total G C x + total G C o.store ≤ _
  omega


end
end FastLDMI.Armed
