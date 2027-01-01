import FastLDMI.MM.Expr
import FastLDMI.MM.Counts

namespace FastLDMI.MM.Schur

open Matrix Finset
namespace Expr
variable {F A B C : Type} [Field F] [DecidableEq F] {m n k u v L : ℕ}

theorem plus_val (x y : Sq F n) : (plus (F := F)).val (x,y) = x+y := rfl
theorem minus_val (x y : Sq F n) : (minus (F := F)).val (x,y) = x-y := rfl

theorem zeros_val (x : A) : (zeros (F := F) (n := n)).val x = 0 := rfl

theorem eye_val (x : A) : (eye (F := F) (n := n)).val x = 1 := by
  ext i j
  change (if decide (i=j) then (1:F) else 0) = _
  simp [Matrix.one_apply]

theorem select_val (p q : Bool) (x : Sq F (n+n)) :
    (selectBlock p q).val x = cut p q x := rfl

theorem place_val (p q : Bool) (x : Sq F n) :
    (placeBlock p q).val x = insertBlock p q x := by
  ext i j
  obtain ⟨a,i,rfl⟩ := halves i
  obtain ⟨b,j,rfl⟩ := halves j
  rw [block_at]
  simp [placeBlock, matrix, pick, both, tag, separate, cell, read, left, right, up, pipe,
    arg, fst, snd, zero]

theorem resize_val (x : Rect F m n) :
    (resize u v).val x = reshape u v x := by
  simp only [resize, Program.resize_val, Program.arg, id, reshape]

theorem diagonal_val (x : Sq F n) : diagonal.val x = diagonalBits x := rfl

theorem count_val (x : Fin n → Bool) :
    (countBits (F := F)).val x = (univ.filter fun i => x i = true).card := by
  change total (fun i => if x i then 1 else (0:ℕ)) = _
  rw [total_eq]
  simp

theorem all_val (x : Fin n → Bool) :
    (allBits (F := F)).val x = true ↔ ∀ i, x i = true := by
  change decide ((countBits (F := F)).val x = n) = true ↔ _
  rw [decide_eq_true_eq, count_val]
  have incl : univ.filter (fun i => x i = true) ⊆ (univ : Finset (Fin n)) := filter_subset _ _
  constructor
  · intro h
    have eq := eq_of_subset_of_card_le incl (by simp [h])
    simpa [Finset.ext_iff] using eq
  · intro h
    simp [h]

/-- The exact time for a two-dimensional loop over an entry expression. -/
def plan (m n t : ℕ) := 1 + loopCost m (1 + loopCost n t)

theorem pair_work (s : Seed) (p : Expr F A B) (q : Expr F A C) :
    (p.pair q).work s = p.work s + q.work s + 2 := rfl

theorem pipe_work (s : Seed) (p : Expr F A B) (q : Expr F B C) :
    (p.pipe q).work s = p.work s + q.work s + 1 := rfl

theorem times_work (s : Seed) (p q : Expr F A (Sq F n)) (hn : 0 < n) :
    (p.times q hn).work s = p.work s + q.work s + 2 + (2 + s.work F n n n n) + 1 := rfl

theorem multiply_work (s : Seed) (p : Expr F A (Rect F m k)) (q : Expr F A (Rect F k n))
    (hl : 0 < L) (hm : m ≤ L) (hn : n ≤ L) (hk : k ≤ L) :
    (p.multiply q hl hm hn hk).work s =
      p.work s + q.work s + 2 + (2 + s.work F L m n k) + 1 := rfl

theorem plus_work (s : Seed) :
    (plus (F := F) (n := n)).work s = plan n n 38 := rfl
theorem minus_work (s : Seed) :
    (minus (F := F) (n := n)).work s = plan n n 38 := rfl
theorem zeros_work (s : Seed) :
    (zeros (F := F) (A := A) (n := n)).work s = plan n n 1 := rfl
theorem eye_work (s : Seed) :
    (eye (F := F) (A := A) (n := n)).work s = plan n n 17 := rfl
theorem select_work (s : Seed) (p q : Bool) :
    (selectBlock (F := F) (n := n) p q).work s = plan n n 23 := rfl
theorem place_work (s : Seed) (p q : Bool) :
    (placeBlock (F := F) (n := n) p q).work s = plan (n+n) (n+n) 73 := rfl
theorem resize_work (s : Seed) :
    (resize (F := F) (m := m) (n := n) u v).work s = Counts.crop n u v := rfl
theorem diagonal_work (s : Seed) :
    (diagonal (F := F) (n := n)).work s = 1 + loopCost n 15 := rfl
theorem count_work (s : Seed) :
    (countBits (F := F) (n := n)).work s = 1 + loopCost n 9 := rfl
theorem all_work (s : Seed) :
    (allBits (F := F) (n := n)).work s = 1 + loopCost n 9 + 7 := rfl

end Expr
end FastLDMI.MM.Schur
