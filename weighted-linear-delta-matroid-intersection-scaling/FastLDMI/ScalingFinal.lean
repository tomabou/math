import FastLDMI.ScalingPass
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Card

/-!
# Recovery of the original integer objective

The public output of the completed-pair problem is a stored mask. The script
ends by reading the reference to that mask. Its mathematical interpretation as
a finite set is used only in the specification.
-/

namespace FastLDMI.Scaling

open Finset

variable {ι X S : Type} {n J m W T : Nat}

def total (c : ι → Int) (s : Finset ι) := ∑ i ∈ s, c i

def marked (b z : ι → Int) := fun i => price (b i) (z i)

def Minimum (allowed : Finset ι → Prop) (c : ι → Int) (s : Finset ι) :=
  allowed s ∧ ∀ u, allowed u → total c s ≤ total c u

theorem sum_clip {f : ι → Int} {B : Nat} (s : Finset ι)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ B) :
    0 ≤ total f s ∧ total f s ≤ ((s.card * B : Nat) : Int) := by
  classical
  unfold total
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have := h i
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.add_mul,Nat.one_mul]
    omega

theorem marks_sum {z : ι → Int} (s : Finset ι) (hcard : s.card ≤ n)
    (hz : ∀ i, BoundedMark J (z i)) :
    0 ≤ total z s ∧ total z s ≤ ((n * (base J + J) : Nat) : Int) := by
  have e := sum_clip (B:=base J + J) (f:=z) s (fun i =>
    ⟨(hz i).nonneg, by have := (hz i).2; omega⟩)
  have := Nat.mul_le_mul_right (base J + J) hcard
  omega

theorem amplify_lt (hn : 0 < n) (J : Nat) : n * (base J + J) < amplify n J := by
  unfold amplify
  rw [Nat.mul_assoc, Nat.mul_add n _ 1, Nat.mul_one]
  omega

theorem total_marked (A : Int) (c z : ι → Int) (s : Finset ι) :
    total (marked (fun i => A * c i) z) s = 4 * (A * total c s - total z s) := by
  simp only [total, marked, price, sum_sub_distrib, ← mul_sum]

/-- A one-unit difference of the original integer objective dominates the
entire perturbation. A tie in the perturbed objective is safe. -/
theorem unmark_le {c z : ι → Int} {s t : Finset ι} (hn : 0 < n)
    (hs : s.card ≤ n) (ht : t.card ≤ n) (hz : ∀ i, BoundedMark J (z i))
    (h : total (marked (fun i => (amplify n J : Int) * c i) z) s ≤
         total (marked (fun i => (amplify n J : Int) * c i) z) t) :
    total c s ≤ total c t := by
  rw [total_marked, total_marked] at h
  have e := marks_sum s hs hz
  have f := marks_sum t ht hz
  have g := amplify_lt hn J
  apply Int.le_of_not_gt
  intro bad
  have gap : total c t + 1 ≤ total c s := by omega
  have p := Int.mul_le_mul_of_nonneg_left gap (Int.natCast_nonneg (amplify n J))
  rw [Int.mul_add, Int.mul_one] at p
  omega

theorem choice_card (s : Finset (Fin m)) (hm : m ≤ n) : s.card ≤ n := by
  have h := card_le_univ s
  rw [Fintype.card_fin] at h
  exact Nat.le_trans h hm

theorem unmark {F : Finset (Fin m) → Prop} {c z : Fin m → Int} {s : Finset (Fin m)}
    (hn : 0 < n) (hm : m ≤ n) (hz : ∀ i, BoundedMark (quota n) (z i))
    (opt : Minimum F (marked (Driver.amplified n c) z) s) :
    Minimum F c s :=
  ⟨opt.1, fun u h => unmark_le hn (choice_card _ hm) (choice_card _ hm) hz (opt.2 u h)⟩

/-- Upper bound at the entrance to a scaled digit. -/
def allowance (n J : Nat) := n * (4 * (1 + base J + 2 * J))

theorem switch_gap {b b' z : Fin m → Int} {s : Finset (Fin m)}
    (hm : m ≤ n) (hz : ∀ i, BoundedMark J (z i)) (next : Follows b b') :
    let old := total (marked b z) s
    let new := total (marked b' (fun _ => base J)) s
    0 ≤ new - 2 * old ∧ new - 2 * old ≤ (allowance n J : Int) := by
  let B := 4 * (1 + base J + 2 * J)
  have h := sum_clip (B:=B)
    (f:=fun i => price (b' i) (base J) - 2 * price (b i) (z i)) s (fun i =>
      ⟨(switch_bound (hz i) (next i)).1,
        by have := (switch_bound (hz i) (next i)).2.1; dsimp only [B]; omega⟩)
  have e := Nat.mul_le_mul_right B (choice_card s hm)
  simp only [total, sum_sub_distrib, ← mul_sum] at h
  dsimp only [total, marked, allowance]
  unfold B at *
  omega

abbrev Answer (m : Nat) (S : Type) := (Fin m → Bool) × S

def support (y : Fin m → Bool) : Finset (Fin m) := univ.filter (fun i => y i = true)

@[simp] theorem mem_support {i : Fin m} {y : Fin m → Bool} :
    i ∈ support y ↔ y i = true := by simp [support]

namespace Driver

def extract (m : Nat) (S : Type) : Code (@Prod.fst (Fin m → Bool) S) := .atom .left

def optimize (P : Routines X (Answer m S) m) : Task (Arg X m) (Fin m → Bool) :=
  Task.seq (solve P) (extract m S).run

def optimizer (P : Routines X (Answer m S) m) : Script P (optimize P) :=
  .seq (program P) (.localOp (extract m S))

/-- A verified reduction from arbitrary signed integer optimization of a
completed family to warm-started single-digit optimization. The optimum
and operation bound refer to the same unique run. -/
theorem optimize_spec {P : Routines X (Answer m S) m}
    {x : X} {F : Finset (Fin m) → Prop}
    {I : (Fin m → Int) → Answer m S → Prop} (det : P.Deterministic)
    (law : DigitLaw P x (reset n) I T)
    (final : ∀ b s, I b s → ∃ z, (∀ i, BoundedMark (quota n) (z i)) ∧
        Minimum F (marked b z) (support s.1))
    (hn : 0 < n) (hm : m ≤ n) (c : Fin m → Int)
    (hc : ∀ i, (c i).natAbs ≤ sourceBound n W) :
    ∃ y t, (∀ v u, optimize P (x,n,c) v u ↔ v = y ∧ u = t) ∧
      Minimum F c (support y) ∧ t ≤ (horizon n W+1) * (T+1024*n) + 2 := by
  obtain ⟨s,hs,r⟩ := pass law hn hm c hc
  obtain ⟨z,hz,opt⟩ := final _ _ hs
  obtain ⟨t,exec,ht⟩ := r.seq ((extract m S).done s)
  refine ⟨s.1,t,?_,unmark hn hm hz opt,ht⟩
  intro v u
  exact ⟨fun a => (optimizer P).deterministic det a exec, by rintro ⟨rfl,rfl⟩; exact exec⟩

end Driver
end FastLDMI.Scaling
