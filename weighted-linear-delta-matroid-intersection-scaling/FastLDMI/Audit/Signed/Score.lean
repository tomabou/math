import FastLDMI.Audit.Signed.Archive
import FastLDMI.TS2.Current.Spool

/-!
# Exact dynamic sums of absolute prices

The accumulator at an internal node of `Pulse.roll` is the value of
the same code on a suffix. The length-dependent multiplication in the
bound is proof arithmetic. The code performs only one scalar addition
per element.
-/
open LDMI Matrix Finset
namespace FastLDMI.Audit.Signed
open Arbor Unroll TS2

variable {V K : Type} [Fintype V]

/-- Largest active stored magnitude, for the bound only. -/
def peak (x : Store V K) : ℤ :=
  (univ.sup fun i => (onFile (stripe x) i).toFinset.sup Int.natAbs : ℕ)

theorem at_peak (x : Store V K) : Filed x (peak x) := by
  intro i u m
  have a := Finset.le_sup (f:=Int.natAbs) (List.mem_toFinset.mpr m)
  have c := Finset.le_sup (f:=fun j => (onFile (stripe x) j).toFinset.sup Int.natAbs)
    (mem_univ i)
  simpa [peak] using Int.ofNat_le.mpr (a.trans c)

variable {b : ℤ} {q : V → ℤ}

theorem norm_box (d : Axis V) (a : Box q b) :
    0 ≤ Activation.norm q ∧ Activation.norm q ≤ d.len*b := by
  refine ⟨sum_nonneg (fun i _ => abs_nonneg _),?_⟩
  have h := sum_le_sum (s:=univ) (f:=fun i => |q i|) (g:=fun _ => b) (fun i _ => a i)
  simpa [Activation.norm,d.length_eq] using h

open Pulse (read roll bind_val ref_val intAdd)

def subtotal (q : V → ℤ) (l : List V) := roll l (fun i => do
  let a ← read q i
  let z ← Pulse.scalar .absolute a
  Pulse.scalar .ofNat z) 0 intAdd

omit [Fintype V] in
theorem subtotal_step (q : V → ℤ) (l : List V) (i : V) :
    (subtotal q (i::l)).val = |q i| + (subtotal q l).val := by
  simp only [subtotal,Pulse.roll_val,List.foldr_cons,bind_val,Pulse.read,Pulse.scalar,
    ref_val,Pulse.Unary.apply,Int.natCast_natAbs,Pulse.intAdd]

omit [Fintype V] in
theorem subtotal_append (q : V → ℤ) (a l : List V) :
    0 ≤ (subtotal q l).val ∧ (subtotal q l).val ≤ (subtotal q (a++l)).val := by
  constructor
  · induction l with
    | nil => exact le_rfl
    | cons i _ ih => rw [subtotal_step];exact add_nonneg (abs_nonneg _) ih
  induction a with
  | nil => exact le_rfl
  | cons i _ ih =>
    rw [List.cons_append,subtotal_step]
    exact ih.trans (le_add_of_nonneg_left (abs_nonneg _))

theorem score_range [DecidableEq V] (d : Axis V) (a : Box q b) (l t : List V) (h : d.indices = l++t) :
    0 ≤ (subtotal q t).val ∧ (subtotal q t).val ≤ (Current.score d q).val ∧
      (Current.score d q).val ≤ d.len*b := by
  obtain ⟨v,w⟩ := subtotal_append q l t
  rw [← h] at w
  exact ⟨v,w,(Current.score_val d q).le.trans (norm_box d a).2⟩

end FastLDMI.Audit.Signed
