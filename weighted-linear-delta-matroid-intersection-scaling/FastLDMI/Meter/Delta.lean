import FastLDMI.Meter.Band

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

variable {n k b : ℕ} {D : Finset V}

def Lift (C : Finset V) (x y : Store V K) (u : ℤ) :=
  ∀ i ∈ C, ∀ j ∈ C, joint y i j = joint x i j + u

theorem Lift.shift (h : Lift C x y u) : Shift C x y u := fun _ a _ c => (h _ a _ c).le

theorem rank_lift (a : 0 < k) (s : k ≤ C.card) (t : 0 < u)
    (z : Lift C x y u) (v : i ∈ C) :
    rank C y i k = rank C x i k + u := by
  apply le_antisymm (rank_shift a t.le z.shift v)
  apply rank_at a (add_pos_of_nonneg_of_pos (rank_nonneg ..) t)
  by_cases h : 0 < rank C x i k
  · apply (rank_spec h).trans
    apply card_le_card
    intro j q
    obtain ⟨r,m⟩ := mem_filter.mp q
    exact mem_filter.mpr ⟨r,by rw [z i v j r]; omega⟩
  apply s.trans
  apply card_le_card
  intro j q
  exact mem_filter.mpr ⟨q,by rw [z i v j q]; have := joint_nonneg x i j; omega⟩

def steps (b n : ℕ) := (bands b).filter (fun k => k ≤ n)

/-- The depth coordinates of one axis, including selected order statistics. -/
def tall (b : ℕ) (C : Finset V) (x : Store V K) (i : V) :=
  joint x i i + ∑ k ∈ steps b C.card, rank C x i k

def heightRate (b : ℕ) (C : Finset V) : ℤ := 1+(steps b C.card).card

def dropAt (b : ℕ) (C : Finset V) (x y : Store V K) (u : ℤ) (i : V) :=
  tall b C x i + heightRate b C * u - tall b C y i

theorem dropAt_eq (b : ℕ) (C : Finset V) (x y : Store V K) (u : ℤ) (i : V) :
    dropAt b C x y u i = joint x i i + u - joint y i i +
      ∑ k ∈ steps b C.card, (rank C x i k + u - rank C y i k) := by
  simp only [dropAt,tall,heightRate,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  ring

theorem rank_top (b : ℕ) (C : Finset V) (x : Store V K) (i : V) :
    tall b C x i = joint x i i + ∑ k ∈ bands b, rank C x i k := by
  unfold tall
  congr 1
  exact sum_subset (filter_subset _ _) fun k w p =>
    rank_too_large (by by_contra! t; exact p (mem_filter.mpr ⟨w,t⟩))


end
end FastLDMI.Meter
