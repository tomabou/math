import NR53.RatioPhysical
import NR53.InverseCode
import NR53.Argmax

/-! Physical readout of the normalized inverse column, for any order
of the two distinguished coordinates and the remaining child axes. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Cofactor
open Matrix Finset Module Skew Wedge

section
variable {F I J U : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [DecidableEq F]

abbrev Packet (F : Type) := (ℕ × ℕ) × (ℕ × ℕ) × Grid F × Grid F

def decode (x : Packet F) :=
  let G := (Elim.invert x.1.1 x.2.2.1).2
  (G x.2.1.2 x.2.1.1,tab (0:F) x.1.2 (fun i => dot x.2.2.2 G x.1.1 i x.2.1.1))

def back (v : J → I → F) (i : I) : Option (Option J) → F
  | none => 0
  | some none => 0
  | some (some j) => v j i

structure Encoded (x : Packet F) (D : Matrix (Option (Option J)) (Option (Option J)) F)
    (v : J → I → F) (e : Option (Option J) ≃ Fin x.1.1) (f : I ≃ Fin x.1.2) : Prop where
  full : (block x.1.1 x.1.1 x.2.2.1).submatrix e e = D
  test : x.2.1.1 = (e none).val
  scalar : x.2.1.2 = (e (some none)).val
  physical : ∀ i j, x.2.2.2 (f i).val (e j).val = back v i j

namespace Encoded
variable {x : Packet F} {D : Matrix (Option (Option J)) (Option (Option J)) F}
  {v : J → I → F} {e : Option (Option J) ≃ Fin x.1.1} {f : I ≃ Fin x.1.2}
  {A : Matrix (Option J) (Option J) F} {z : Option J → F}

omit [Fintype I] [DecidableEq I] in
theorem entry (h : Encoded x D v e f) (r : Regular D) (i j) :
    (Elim.invert x.1.1 x.2.2.1).2 (e i).val (e j).val = D⁻¹ i j := by
  have l : IsUnit (block x.1.1 x.1.1 x.2.2.1) :=
    (Matrix.isUnit_submatrix_equiv e e).mp (h.full.symm ▸ (regular_iff.mp r))
  have q := Elim.invert_spec x.1.1 x.2.2.1
  change block _ _ (Elim.invert _ _).2 (e i) (e j) = _
  rw [q.2 (q.1.mpr l),← h.full,inv_submatrix_equiv,submatrix_apply]

def exposed (f : I ≃ Fin x.1.2) : Option I → F :=
  Skew.cons (decode x).1 (fun i => (decode x).2 (f i).val)

omit [Fintype I] [DecidableEq I] in
theorem result (h : Encoded x (border A z) v e f) (r : Regular (border A z)) :
    exposed (x:=x) f = transfer v (column A z) := by
  ext (_|i)
  · change (Elim.invert x.1.1 x.2.2.1).2 x.2.1.2 x.2.1.1 = _
    rw [h.test,h.scalar,h.entry r]
    rfl
  · change tab (0:F) x.1.2 (fun k => dot x.2.2.2
      (Elim.invert x.1.1 x.2.2.1).2 x.1.1 k x.2.1.1) (f i).val = _
    rw [tab,ite_eq_left (f i).isLt,h.test,dot,← Equiv.sum_comp e,Fintype.sum_option,
      Fintype.sum_option]
    simp only [h.physical,h.entry r,back,zero_mul,zero_add]
    change _ = (∑ j, column A z (some j) • v j) i
    rw [Finset.sum_apply]
    apply sum_congr rfl
    intro j _
    rw [Pi.smul_apply,smul_eq_mul,mul_comm]
    rfl

end Encoded

end

/-! Cost of the inverse and of every scalar product used to
recover the full outgoing vector. The physical dimension can exceed
the order of the regular submatrix. -/
section
variable {F : Type} [Field F] [DecidableEq F] {α : Type*} {s : ℝ}

omit [DecidableEq F] in
theorem sum_scan (A B : Grid F) (i j n : ℕ) :
    scan (0:F) (fun k y => y+A i k*B k j) n = dot A B n i j := by
  unfold dot
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [scan,ih,Fin.sum_univ_castSucc];rfl

def fee (s : ℝ) (x : Packet F) := (x.1.1:ℝ)^s + x.1.2 * (x.1.1:ℝ)

theorem paid_decode (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (x : α → Packet F) (h : ∀ i, 0 < (x i).1.1) :
    Paid F x (fun i => decode (x i)) (fun i => fee s (x i)) := by
  let n := fun i => (x i).1.1
  let t := fun i => (x i).1.2
  let T := fun i => fee s (x i)
  have l : ∀ i, (n i:ℝ)^s ≤ T i := fun i => le_add_of_nonneg_right (by positivity)
  have u : Budget (fun i => (n i:ℝ)) := Budget.of_nat h
  have b : Budget T := fun i => ((u.pow (show 0 ≤ s by linarith)) i).trans (l i)
  have q := Paid.input (F:=F) (a:=x) (T:=T)
  have a := (q.fst.fst.pair q.snd.snd.fst).seq
    ((Elim.paid_invert P hs n (fun i => (x i).2.2.1) h).mono l)
  have k := q.snd.fst
  have r := (a.snd.pair k).thenFixed
    ((Fixed.left.get Fixed.right.snd).get Fixed.right.fst) b
  refine r.pair ?_
  have src := q.fst.pair (k.fst.pair (q.snd.snd.snd.pair a.snd))
  apply src.seq
  let W := (ℕ × ℕ) × ℕ × Grid F × Grid F
  let data := fun i => ((n i,t i),(x i).2.1.1,(x i).2.2.2,
    (Elim.invert (n i) (x i).2.2.1).2)
  have v := Fixed.var (F:=F) (X:=W)
  apply Paid.tabulate (n:=t) b u 1 _ (v.fst.snd.paid data b)
    ((Fixed.lit 0).paid data b)
  · have m := Fixed.var (F:=F) (X:=W × ℕ)
    have z := Fixed.var (F:=F) (X:=((W × ℕ) × ℕ) × F)
    have w := z.fst.fst.fst.snd
    have cell := z.snd.add (((w.snd.fst.get z.fst.fst.snd).get z.fst.snd).mul
      ((w.snd.snd.get z.fst.snd).get w.fst))
    exact (m.fst.fst.fst.payScan (Fixed.lit 0) cell
      (fun j : Tick t => (data j.1,j.2.val)) (fun j => u j.1)
      (fun _ => le_rfl)).congr (fun j => sum_scan _ _ _ _ _)
  · intro i
    rw [Nat.cast_one,one_mul]
    exact le_add_of_nonneg_left (by positivity)

end

end NR53.Cofactor
