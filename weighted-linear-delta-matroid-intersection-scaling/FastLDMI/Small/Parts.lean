import FastLDMI.Small.Spec

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}

def sons (C : Finset V) (m : V → V) := C.filter fun i => m i = i
def part (C : Finset V) (m : V → V) (i : V) := C.filter fun j => m j = i
def crosses (C : Finset V) (m : V → V) :=
  ∑ i ∈ C, ∑ j ∈ C, if m i = m j then 0 else (part C m (m j)).card

@[simp] theorem mem_sons : i ∈ sons C m ↔ i ∈ C ∧ m i = i := mem_filter
@[simp] theorem mem_part : j ∈ part C m i ↔ j ∈ C ∧ m j = i := mem_filter

theorem part_def (C : Finset V) (m : V → V) (i : V) :
    inside (part C m i) = region (inside C) m i := by ext; exact mem_part

theorem smaller (C : Finset V) (m : V → V) (i : V) : part C m i ⊆ C := filter_subset .. 

theorem source (s : Surface P (inside C) b L) (z : i ∈ C) :
    b.m i ∈ sons C b.m := mem_sons.mpr ⟨s.internal z,s.fixed _ z⟩

theorem childAt (z : i ∈ sons C m) : i ∈ part C m i := mem_part.mpr (mem_sons.mp z)

theorem strict (y : Branch P (inside C) h q L l f b M) :
    1 < (sons C b.m).card := by
  obtain ⟨i,z,w⟩ := y.split
  exact one_lt_card_iff.mpr ⟨_,_,source y.low z,source y.low y.center,w⟩

theorem decrease (y : Branch P (inside C) h q L l f b M) (i : V) :
    (part C b.m i).card < C.card := by
  apply card_lt_card
  refine ⟨smaller ..,fun g => ?_⟩
  obtain ⟨j,t,d⟩ := y.split
  exact d ((mem_part.mp (g t)).2.trans (mem_part.mp (g y.center)).2.symm)

theorem partsum (s : Surface P (inside C) b L) {R : Type} [AddCommMonoid R] (φ : V → R) :
    (∑ i ∈ sons C b.m, ∑ j ∈ part C b.m i, φ j) = ∑ j ∈ C, φ j :=
  sum_fiberwise_of_maps_to (fun _ => source s) φ

theorem partition (s : Surface P (inside C) b L) :
    (∑ i ∈ sons C b.m, (part C b.m i).card) = C.card := by
  simpa using partsum s (fun _ => (1:ℕ))

theorem crosscube (s : Surface P (inside C) b L) :
    crosses C b.m + (∑ i ∈ sons C b.m, (part C b.m i).card^3) ≤ C.card^3 := by
  rw [crosses,sum_comm,← partsum s,← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ sons C b.m, (part C b.m i).card * C.card^2 := by
      refine sum_le_sum fun i _ => ?_
      have d : (part C b.m i).card ≤ C.card := card_le_card (smaller ..)
      have g : (∑ j ∈ part C b.m i, ∑ k ∈ C,
          if b.m k = b.m j then 0 else (part C b.m (b.m j)).card) =
          (part C b.m i).card * (#{k ∈ C | ¬ b.m k = i} * (part C b.m i).card) := by
        rw [← Nat.nsmul_eq_mul,_root_.smul_eq_mul]
        have t (j) (w : j ∈ part C b.m i) :
            (∑ k ∈ C, if b.m k = b.m j then 0 else (part C b.m (b.m j)).card) =
              #{k ∈ C | ¬ b.m k = i} * (part C b.m i).card := by
          rw [(mem_part.mp w).2]
          simp only [← ite_not (b.m _ = i),← sum_filter,sum_const,smul_eq_mul]
        rw [sum_congr rfl t,sum_const,smul_eq_mul]
      rw [g]
      have e : (part C b.m i).card + #{k ∈ C | ¬ b.m k = i} = C.card :=
        card_filter_add_card_filter_not _
      calc
        _ = (part C b.m i).card * ((part C b.m i).card * C.card) := by
          rw [← e]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul_right _ d)
    _ = _ := by rw [← sum_mul,partition s]; ring


end
end FastLDMI.Small
