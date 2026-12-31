import Rank2.Fast.Power
import Rank2.Integral

/-! Costed construction of a key from an arbitrarily long alphabet.
Work depends only on the fixed radix k. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Code Elim Matrix

def nodes (a : Fin d → K) (hd : 2*k ≤ d) : Fin (2*k) → K :=
  fun i => a (i.castLE hd)

def takeNodes (hd : 2*k ≤ d) : Code (Point d) (Point (2*k)) :=
  .tab fun i => atIdx .arg (i.castLE hd)

def powers (k : ℕ) : Code (Point (2*k)) (Square k) :=
  matrix fun i j => Fast.pow (atIdx .arg i) j.val

abbrev Inv (k : ℕ) := Solve (Fin (2*k)) (Fin (2*k))

def key (hd : 2*k ≤ d) (q : Inv k) : Code (Point d) (Key k) :=
  (takeNodes hd).seq (.pair .arg (((powers k).seq q).seq .snd))

def keyW (k w : ℕ) := 2*k*4+(matCost (2*k) (2*k) (3*(2*k)+1)+w)
def keyH (k G b : ℕ) := solveH (2*k) G ((b+2)*(2*k)+2) + b + 2

variable [DecidableEq K] {a : Fin d → K} {z : Fin (2*k) → K} {G : ℕ}

theorem powers_ok (hz : Stage.Bounded g b z) :
    Expr g (powers k) z (vandermonde z) (matCost (2*k) (2*k) (3*(2*k)+1))
      ((b+2)*(2*k)+2) := by
  have hc (i j : Fin (2*k)) : Cell g (Fast.pow (atIdx .arg i : Code (Point (2*k)) _) j.val)
      z (vandermonde z i j) (3*(2*k)+1) ((b+2)*(2*k)+2) := by
    have he : Cell g (atIdx .arg i : Code (Point (2*k)) _) z (z i) 2 b :=
      ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hz i⟩
    exact (he.pow j.val).relax (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ j.isLt.le) _)
  exact ⟨by simpa only [Fintype.card_fin,powers] using (matrix_meets (M := vandermonde z) (fun i j => (hc i j).1)),fun i j => (hc i j).2⟩

theorem key_ok {q : Inv k} (hq : Gauss q w (4*(2*k)) G)
    (hd : 2*k ≤ d) (ha : Stage.Alphabet g b a) :
    let z := nodes a hd
    ∃ W : GridMat k K,
      Meets ((key hd q).run (height g) a) (z,fun i j => W i j) (keyW k w) (keyH k G b) ∧
      Small g (keyH k G b) W ∧ W * vandermonde z = 1 := by
  let z := nodes a hd
  have hi : Function.Injective z := fun _ _ he => Fin.ext (congrArg (@Fin.val d) (ha.1 he))
  have hz : Stage.Bounded g b z := fun i => ha.2 (i.castLE hd)
  have hw : Meets ((takeNodes hd).run (height g) a) z (2*k*4) 0 := by
    have hp (i : Fin (2*k)) : Meets ((atIdx .arg (i.castLE hd) : Code (Point d) _).run
        (height g) a) (z i) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
    simpa only [Fintype.card_fin,takeNodes] using Code.tab_meets hp
  obtain ⟨r,W,⟨_,_,hpin⟩,_,hm⟩ := solve_expr (powers_ok hz) hq (Fintype.card_fin _).le
  have he : IsUnit (vandermonde z).det := isUnit_iff_ne_zero.mpr
    (det_vandermonde_ne_zero_iff.mpr hi)
  have ht := congrArg (fun M => (vandermonde z)⁻¹ * M) hpin.exact
  simp only [← Matrix.mul_assoc,nonsing_inv_mul _ he,one_mul] at ht
  have h₀ : Meets ((Code.arg : Code (Point (2*k)) _).run (height g) z) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hl := hm.1
  unfold Reads at hl
  exact ⟨W,(seq_meets hw (pair_meets h₀ hl)).weaken (by unfold keyW; omega)
    (by unfold keyH; omega),hm.2.mono (by unfold keyH; omega),ht⟩

theorem key_poly (k G : ℕ) {α : Type} {L b : α → ℕ} (hb : Poly L b) :
    Poly L (fun x => keyH k G (b x)) := by
  have ht := Poly.const L (2*k)
  have h₂ := Poly.const L 2
  exact ((ht.solve (Poly.const L G) (((hb.add h₂).mul ht).add h₂)).add hb).add h₂

theorem get_inv (k : ℕ) (hk : 2 ≤ k) :
    ∃ (q : Inv k) (w G : ℕ), Gauss q w (4*(2*k)) G := by
  obtain ⟨G,_,_,hf⟩ := speed_of_square (by norm_num) (MM.square (by norm_num : (0:ℝ) < 1))
  obtain ⟨q,w,hq,_⟩ := hf (2*k) (by omega) _ _ (Fintype.card_fin _).le (Fintype.card_fin _).le
  exact ⟨q,w,_,hq⟩

end Rank2.Fast

