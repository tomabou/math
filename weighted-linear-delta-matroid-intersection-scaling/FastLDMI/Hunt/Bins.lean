import FastLDMI.Hunt.Count

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

def light (m : V → V) (C : Finset V) (h : V) := C.filter fun j => m j ≠ h

def pairs (m : V → V) (C : Finset V) :=
  ∑ i ∈ C, ∑ j ∈ C, if m i ≠ m j then 1 else (0 : ℕ)

theorem light_count (m : V → V) (C : Finset V) (h : V) :
    count m C h + (light m C h).card = C.card :=
  card_filter_add_card_filter_not (fun i => m i = h)

theorem light_mono {m : V → V} (a : Largest m C h) (j : V) :
    (light m C h).card ≤ (light m C j).card := by
  have := light_count m C h; have := light_count m C j; have := a j; omega

theorem light_pairs {m : V → V} (a : Largest m C h) :
    C.card * (light m C h).card ≤ pairs m C := by
  rw [pairs,← Nat.nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => (light_mono a (m i)).trans ?_
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_le_card
  intro j y
  have b := mem_filter.mp y
  exact mem_filter.mpr ⟨b.1,Ne.symm b.2⟩

theorem product_bound (d : Axis V) {m : V → V} (a : Largest m C h) :
    (C.card+1)*((light m C h).card+1) ≤ 2*(d.len+1)+pairs m C := by
  rw [Axis.length_eq,Nat.add_mul,one_mul,Nat.mul_add,mul_one]
  have := light_pairs a; have := card_le_univ (light m C h); have := card_le_univ C; omega

structure Bins (V : Type) where
  hub : V
  major : List V
  minor : List V

structure Partition (m : V → V) (C : Finset V) (x : Bins V) : Prop where
  large : Largest m C x.hub
  major : Order C x.major
  minor : Order (light m C x.hub) x.minor

def smaller (d : Axis V) (m : V → V) (C : Finset V) (h : V) := mask d fun i => do
  let z ← bit C i
  let j ← read m i
  let b ← equal d j h
  let p ← Pulse.neg b
  both z p

theorem smaller_val (d : Axis V) (m : V → V) (C : Finset V) (h : V) :
    (smaller d m C h).val = light m C h := by
  ext i
  simp only [smaller,mask_val,Axis.mem_bits,bind_val,both_val,neg_val,equal,Pulse.read,bit,
    decide_eq_true_eq,light,mem_filter,ne_eq]

theorem smaller_le (d : Axis V) (m : V → V) (C : Finset V) (h : V) :
    (smaller d m C h).time ≤ 4+d.len*23 := by
  refine mask_le d (n:=19) ?_
  intro i
  simp [bind_time,bit,Pulse.read,equal,both,Pulse.neg,test_time]

def prepare (d : Axis V) (m : V → V) (C : Finset V) (h : V) := do
  let p ← collect d C
  let i ← largest d m p h
  let l ← smaller d m C i
  let b ← collect d l
  ref (Bins.mk i p b)

theorem prepare_spec (d : Axis V) (m : V → V) (C : Finset V) (h : V) :
    (prepare d m C h).Ensures (Partition m C) (160*(d.len+1)) := by
  have n := order_collect d C
  let i := (largest d m (collect d C).val h).val
  constructor
  · simp only [prepare,bind_val,ref_val,smaller_val]
    exact ⟨largest_ok d m n h,n,order_collect _ _⟩
  simp only [prepare,bind_time,smaller_val,ref_time]
  have := collect_le d C
  have := largest_le d m n h
  have := smaller_le d m C i
  have := collect_le d (light m C i)
  unfold i at *; omega


end
end FastLDMI.Hunt.Code
