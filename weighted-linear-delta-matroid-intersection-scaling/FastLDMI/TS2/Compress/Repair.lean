import FastLDMI.TS2.Compress.Absence

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Compress

open Port
open Star (unitVec target)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {B : Matrix V V K} {f y x b : V → K} {p r h i j : V}
    {t d J R : Finset V} {s : Slots V} {w : V → ℕ}

variable {X : Matrix V V K}

structure Tips (B : Matrix V V K) (t : Finset V) (f : V → K)
    (R : Finset V) (X : Matrix V V K) : Prop where
  out : ∀ r ∈ R, r ∉ t
  support : ∀ r ∈ R, Supp t (X r)
  signal : ∀ r ∈ R, ∀ y, KernelTest B (insert r t) f y ↔ y r + y ⬝ᵥ X r ≠ 0

def tail (R : Finset V) (b : V → K) (X : Matrix V V K) :=
  ∑ i ∈ R, b i • X i

def cap (p : V) (R : Finset V) (b : V → K) (X : Matrix V V K) :=
  unitVec K p + tail R b X

theorem cap_dot (p : V) (R : Finset V) (b y : V → K) (X : Matrix V V K) :
    y ⬝ᵥ cap p R b X = y p + ∑ i ∈ R, b i * (y ⬝ᵥ X i) := by
  simp [cap,tail,dotProduct_add,Star.dot_unit,dotProduct_sum,dotProduct_smul]

theorem Tips.supp (z : Tips B t f R X) (b : V → K) : Supp t (tail R b X) := by
  intro i n
  simp only [tail,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_eq_zero fun j m => by rw [z.support j m i n,mul_zero]

theorem Tips.signal_cap (z : Tips B t f R X) (g : Rebuild B t f p R b)
    (a : Alt B) (w : Wide B t f) (l : p ∉ t) (k : p ∉ R) :
    Signal B (insert p t) f (cap p R b X) := by
  intro y
  let d : V → K := fun i => if i ∈ R then -(y ⬝ᵥ X i) else y i
  have e (j) (m : j ∈ t) : d j = y j := by
    simp [d,show j ∉ R from fun h => z.out _ h m]
  have n (r) (m : r ∈ R) (_ : b r ≠ 0) : ¬ KernelTest B (insert r t) f d := by
    have q : d ⬝ᵥ X r = y ⬝ᵥ X r := by
      apply sum_congr rfl
      intro j _
      by_cases h : j ∈ t
      · rw [e _ h]
      · rw [z.support _ m _ h,mul_zero,mul_zero]
    rw [z.signal r m,q]
    simp [d,m]
  have u : ∀ j ∈ insert p t, y j = d j := by
    intro j m
    rcases mem_insert.mp m with rfl|m
    · simp [d,k]
    · exact (e j m).symm
  rw [probeCongr u,g.alone a l n,and_iff_right w,cap_dot,drift,
    show d p = y p from by simp [d,k],
    sum_congr (s₁ := R) (s₂ := R) (f := fun i => b i * d i) (g := fun i => -(b i * (y ⬝ᵥ X i)))
      rfl (fun i m => by simp [d,m]),sum_neg_distrib, sub_neg_eq_add]

end Compress

end
end FastLDMI.TS2
