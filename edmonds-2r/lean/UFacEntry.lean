import UFacViews
import UMatrix
import UNet

/-! # Evaluating a pencil and assembling the shared entry networks

The operations in this module are independent of the choice of field.
The first procedure reads the original coefficient slots. The second
uses five matrix products and three entrywise operations. Its result
is a family of views sharing the same interaction matrix, one output
vector per row and one input vector per column.
-/

set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform
variable {I J K F : Type} [Ix I] [Ix J] [Ix K]

namespace Job

def eval (A : Matrix J K Slot) (B : I → Matrix J K Slot) (x : I → Slot) :
    Job (Matrix J K Slot) :=
  matrix fun i j => do
    let d ← dot x (fun k => B k i j)
    add (A i j) d

def entries (w : UpdateSlots I J K) (A : Matrix J K Slot) (G : Matrix K J Slot) :
    Job (J → K → Network I) := do
  let gu ← mm G w.left
  let lgu ← mm w.right gu
  let agu ← mm A gu
  let ga ← mm G A
  let lga ← mm w.right ga
  let coeff ← matrix fun i j => neg (lgu i j)
  let outs ← matrix fun i j => sub (w.left i j) (agu i j)
  let inps ← matrix fun i j => sub (w.right i j) (lga i j)
  return fun i j => ⟨coeff,outs i,fun k => inps k j⟩

end Job

variable [Field F] [Height F] [DecidableEq F] [Fintype I] [Fintype J] [Fintype K]
    {s : Tape F} {N L L' : ℕ} {A : Matrix J K Slot} {B : I → Matrix J K Slot}
    {M : Matrix J K F} {P : I → Matrix J K F} {x : I → Slot} {v : I → F}

namespace Checks

theorem eval (a : s.Mat A M L) (b : ∀ i, s.Mat (B i) (P i) L)
    (hx : s.Vec x v L) (hI : card I ≤ N) (hJ : card J ≤ N) (hK : card K ≤ N) :
    Checks s (Job.eval A B x) (evalFee N) (hEval N L)
      (fun t z => t.Mat z (value M P v) (hEval N L)) := by
  unfold Job.eval
  apply Checks.mono (hc := Coeff.eval_cost hI hJ hK) (hh := le_rfl)
  refine mat (c := card I * 48 + 4 + 6) ?_
  intro i j t st
  have height := Factor.eval_height (L := L) hI
  have w : t.Vec (fun k => B k i j) (fun k => P k i j) L :=
    fun k => (b k i j).use st
  refine (dot (hx.use st) w).bind' (d := 6) le_rfl (by omega) ?_
  intro u tu d hd
  refine ((add ((a i j).use (st.trans tu)) hd).map ?_).mono le_rfl height
  intro _ _ _ sum
  exact (sum.mono height).congr (by simp [value,Matrix.sum_apply,smul_eq_mul])

open Factor

private theorem product {T : Type} [Ix T] [Fintype T]
    {R : Matrix K T Slot} {W : Matrix K T F}
    (a : s.Mat A M L) (b : s.Mat R W L') (hJ : card J ≤ 2*N)
    (hK : card K ≤ N) (hT : card T ≤ 2*N) :
    Checks s (Job.mm A R) (Coeff.productFee N) (1 + N * (L + L' + 2))
      (fun t z => t.Mat z (M * W) (1 + N * (L + L' + 2))) := by
  have ht := Nat.add_le_add_left (Nat.mul_le_mul_right (L+L'+2) hK) 1
  exact ((mm a b).map (fun _ _ _ p => p.mono ht)).mono (Coeff.mm_cost hJ hK hT) ht

private theorem negative {R : Matrix I I Slot} {W : Matrix I I F}
    (w : s.Mat R W (secondHt N L)) (hI : card I ≤ 2*N) :
    Checks s (Job.matrix (fun i j => Job.neg (R i j))) (Coeff.productFee N) (hEntry N L)
      (fun t z => t.Mat z (-W) (hEntry N L)) := by
  refine (mat (c := 6) ?_).mono (Coeff.component_cost hI hI) (second_height N L)
  intro i j t st
  exact (neg ((w i j).use st)).map (fun _ _ _ p => p.mono (second_height N L))

private theorem difference {R : Matrix J K Slot} {W : Matrix J K F}
    (a : s.Mat A M L) (b : s.Mat R W (secondHt N L))
    (hJ : card J ≤ 2*N) (hK : card K ≤ 2*N) :
    Checks s (Job.matrix (fun i j => Job.sub (A i j) (R i j))) (Coeff.productFee N)
      (hEntry N L) (fun t z => t.Mat z (M - W) (hEntry N L)) := by
  refine (mat (c := 6) ?_).mono (Coeff.component_cost hJ hK) (out_height N L)
  intro i j t st
  exact (sub ((a i j).use st) ((b i j).use st)).map
    (fun _ _ _ p => p.mono (out_height N L))

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {w : UpdateSlots I J K} {u : MatUpdate I J K F} {G : Matrix K J Slot} {D : Matrix K J F}

theorem entries (hs : s.Upd w u L) (a : s.Mat A M L) (g : s.Mat G D L)
    (hI : card I ≤ N) (hJ : card J ≤ N) (hK : card K ≤ N) :
    Checks s (Job.entries w A G) (entryFee N) (hEntry N L)
      (fun t z => ∀ i j, t.Net (z i j) (matEntry u M D i j) (hEntry N L)) := by
  have hT : card (I × Bool) ≤ 2*N := by rw [card_prod,card_bool]; omega
  have j2 : card J ≤ 2*N := by omega
  have k2 : card K ≤ 2*N := by omega
  unfold Job.entries
  rw [Coeff.entry_cost N]
  refine (product g hs.left k2 hJ hT).bind' (d := 7 * Coeff.productFee N)
    (by omega) (first_height N L) ?_
  intro s₁ h₁ _ gu
  refine (product (hs.right.use h₁) gu hT hK hT).bind' (d := 6 * Coeff.productFee N)
    (by omega) (second_height N L) ?_
  intro s₂ h₂ _ lgu
  have st₂ := h₁.trans h₂
  refine (product (a.use st₂) (gu.use h₂) j2 hK hT).bind' (d := 5 * Coeff.productFee N)
    (by omega) (second_height N L) ?_
  intro s₃ h₃ _ agu
  have st₃ := st₂.trans h₃
  refine (product (g.use st₃) (a.use st₃) k2 hJ k2).bind' (d := 4 * Coeff.productFee N)
    (by omega) (first_height N L) ?_
  intro s₄ h₄ _ ga
  have st₄ := st₃.trans h₄
  refine (product (hs.right.use st₄) ga hT hK k2).bind' (d := 3 * Coeff.productFee N)
    (by omega) (second_height N L) ?_
  intro s₅ h₅ _ lga
  have h₃₅ := h₄.trans h₅
  refine (negative (L := L) (lgu.use (h₃.trans h₃₅)) hT).bind' (d := 2 * Coeff.productFee N)
    (by omega) le_rfl ?_
  intro s₆ h₆ _ coeff
  have h₃₆ := h₃₅.trans h₆
  have st₆ := st₃.trans h₃₆
  refine (difference (hs.left.use st₆) (agu.use h₃₆) j2 hT).bind'
    (d := Coeff.productFee N) (by omega) le_rfl ?_
  intro s₇ h₇ _ out
  refine (difference (hs.right.use (st₆.trans h₇)) (lga.use (h₆.trans h₇)) hT k2).bind'
    (d := 0) le_rfl le_rfl ?_
  intro s₈ h₈ _ inp
  refine .done ?_
  intro i j
  refine ⟨(coeff.use (h₇.trans h₈)).congr ?_, ?_, ?_⟩
  · ext α β
    exact (entry_coeff u M D i j α β).symm
  · intro α
    exact ((out i α).use h₈).congr (entry_out u M D i j α).symm
  · intro α
    exact (inp α j).congr (entry_inp u M D i j α).symm

end Checks
end SymbolicRank.Uniform
