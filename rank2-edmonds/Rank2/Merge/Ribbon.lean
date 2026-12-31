import Rank2.Merge.Ordered
import Rank2.Fast.Product

/-! Products of matrices of polynomials. A common denominator is tracked
for the whole coefficient array at a node of the binary tree. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Fast Polynomial Code
variable {P : ℕ[X]}

abbrev Pos (r : ℕ) := Fin (r+1) × Fin (r+1)
abbrev Tile (r k : ℕ) := Table (Pos r) (Point k)

def tile (a : Tile r k K) : Sq r K[X] := Matrix.of fun i j => poly (a (i,j))
def array (k : ℕ) (A : Sq r K[X]) : Tile r k K := fun ij => vec k (A ij.1 ij.2)

def ribbon (a : Fin n → Tile r k K) := word (fun i => tile (a i))

def H (r k n h : ℕ) := (h*((r+1)*(r+1)*k)+k+(r+1))*n^2

theorem H_mono (r k h : ℕ) (hn : n ≤ m) : H r k n h ≤ H r k m h := by
  unfold H; gcongr

theorem H_step (r k h : ℕ) (hn : 0 < n) :
    H r k n h + H r k n h + 2*(k*n) + (r+1) ≤ H r k (2*n) h := by
  have hn' : n ≤ n^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have hx := Nat.mul_le_mul_left k hn'
  have hy := Nat.mul_le_mul_left (r+1) (hn.trans_le hn')
  unfold H
  ring_nf at hx hy ⊢
  omega

structure Sized (g : Gauge K) (n h : ℕ) (A : Sq r K[X]) : Prop where
  short : ∀ i j, Short n (A i j)
  pack : ∃ d, ∀ i j l, Fits g d h ((A i j).coeff l)

theorem Sized.fits {A : Sq r K[X]} (ha : Sized g n h A) (m : ℕ) :
    Low g (h+2) (Tile r m) (array m A) := by
  obtain ⟨d,hd⟩ := ha.pack
  exact fun _ _ => (hd _ _ _).height_le

theorem Sized.bound {A : Sq r K[X]} (ha : Sized g n h A) (i j : Fin (r+1)) :
    Packed g h (A i j) := by
  obtain ⟨d,hd⟩ := ha.pack
  exact ⟨d,hd i j⟩

theorem Sized.tile_ok (a : Tile r k K) (ha : Low g h (Tile r k) a) :
    Sized g (k*1) (H r k 1 h) (tile a) := by
  rw [Nat.mul_one]
  refine ⟨fun _ _ => poly_short _,?_⟩
  obtain ⟨d,hd,hb,hf⟩ := Fits.common
    (u := fun ij : Pos r × Fin k => a ij.1 ij.2) (g:=g) (b:=h) (fun ij => ha _ _)
  simp only [Pos,Fintype.card_prod,Fintype.card_fin,← Nat.mul_assoc] at hb hf
  refine ⟨d,fun i j l => ?_⟩
  simp only [tile,of_apply,poly_peek,peek]
  split
  next hl =>
    exact (hf ((i,j),⟨_,hl⟩)).mono (by simp [H,← Nat.mul_assoc]; omega)
  next hl =>
    exact (Fits.zero _ hd hb).mono (by simp [H,← Nat.mul_assoc]; omega)

theorem Sized.mul {A B : Sq r K[X]} (ha : Sized g (k*n) (H r k n h) A)
    (hb : Sized g (k*n) (H r k n h) B) (hn : 0 < n) :
    Sized g (k*(2*n)) (H r k (2*n) h) (A*B) := by
  have hs (i j m : Fin (r+1)) : Short (2*(k*n)) (A i m * B m j) := by
    rw [two_mul]
    exact (ha.short i m).mul (hb.short m j)
  rw [show k*(2*n) = 2*(k*n) by ring]
  refine ⟨fun i j l hl => ?_,?_⟩
  · rw [Matrix.mul_apply,finsetSum_coeff]
    exact Finset.sum_eq_zero fun m _ => hs i j m l hl
  obtain ⟨d,hd⟩ := ha.pack
  obtain ⟨e,he⟩ := hb.pack
  let F := H r k n h + H r k n h
  have hd₀ := (hd 0 0 0).mul (he 0 0 0)
  refine ⟨d*e,fun i j l => ?_⟩
  have hu (m : Fin (r+1)) : Fits g (d*e) (F+2*(k*n)) ((A i m * B m j).coeff l) := by
    by_cases hl : 2*(k*n) ≤ l
    · rw [hs i j m l hl]; exact hd₀.zero'.mono (Nat.le_add_right ..)
    · rw [coeff_mul]
      refine Fits.sum hd₀.1 hd₀.2.1 (fun a => (hd i m a.1).mul (he m j a.2)) ?_
      rw [Finset.Nat.card_antidiagonal]
      exact (show l+1 ≤ 2*(k*n) by omega).trans Nat.lt_two_pow_self.le
  rw [Matrix.mul_apply,finsetSum_coeff]
  exact (Fits.sum (hu 0).1 (hu 0).2.1 hu
    (by rw [Finset.card_univ,Fintype.card_fin]; exact Nat.lt_two_pow_self.le : Finset.univ.card (α := Fin (r+1)) ≤ 2^(r+1))).mono
    (H_step _ _ _ hn)

theorem ribbon_halves (a : Fin (2*n) → Tile r k K) :
    ribbon a = ribbon (fun i => a (half 0 i)) * ribbon (fun i => a (half 1 i)) := by
  rw [ribbon,group_word]
  simp only [word,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one]
  rfl

theorem ribbon_ok (hn : Dyad n) (a : Fin n → Tile r k K)
    (ha : ∀ i, Low g h (Tile r k) (a i)) : Sized g (k*n) (H r k n h) (ribbon a) := by
  revert a
  refine dyadic (X := fun n => ∀ a : Fin n → Tile r k K, (∀ i, Low g h (Tile r k) (a i)) →
    Sized g (k*n) (H r k n h) (ribbon a)) ?_ ?_ hn
  · intro a ha
    simpa [ribbon,word] using Sized.tile_ok (a 0) (ha 0)
  · intro n hn ih a ha
    rw [ribbon_halves]
    exact (ih _ (fun _ => ha _)).mul (ih _ (fun _ => ha _)) hn.pos

end Rank2.Merge
