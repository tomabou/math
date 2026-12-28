import GMP.Queries.Bounds.Space

/-!
# Initial credit and the single-edit price

The coefficient includes migration of each slot through the color list,
the search retries in the short regime and the entire storage allowance.
-/

namespace GMP.Queries.Bounds

open GMP.Cost GMP.Structures GMP.Shell.Meta Levels Classes Posts
open Keys (Bit)

variable {n m ℓ p w b c d A : ℕ} {v : Kind} {R Y V : Type}
  {f : System R Y} {P : Log V R Y}

def openRate (b c s z : ℕ) :=
  24 + 14*46*(2*b) + 2*(z*c) + 46*s + 46*(2*s)*b + 46*(20*s+400)

theorem numerical {W N B k s z : ℕ}
    (pos : 0 < W) (r : N*A*k ≤ W*46) (wide : N.log2 ≤ b) (room : B ≤ W*z)
    (f : 0 < A) (a : 0 < k) (fee : d+80 ≤ A*s) :
    initial N b B c + (d+19)*N + 10 + (2*d+40)*(N*N.log2) + N*allowance (A*s) k ≤
      W*openRate b c s z := by
  have r' := (Nat.le_mul_of_pos_right (N*A) a).trans r
  have n := (Nat.le_mul_of_pos_right N f).trans r'
  have e := Nat.mul_le_mul_right (2*b) n
  have q := Nat.mul_le_mul_right c room
  have d₁ := (Nat.mul_le_mul_left N fee).trans_eq (Nat.mul_assoc N A s).symm
  have d₂ := d₁.trans (Nat.mul_le_mul_right s r')
  have d₃ := Nat.mul_le_mul d₂ wide
  have co := Nat.mul_le_mul_right s r
  have extra := (Nat.mul_le_mul_right k (Nat.le_mul_of_pos_right N f)).trans r
  unfold initial allowance openRate
  ring_nf at e q d₂ d₃ co extra ⊢
  omega

theorem opening (h : Input n m ℓ p) (l : Local R n m) (a : Complete f P n m ℓ p v) :
    let π := account h l a
    let y := f.price π.h
    π.opening ≤ total n m ℓ p v *
      openRate π.b y (rate π.b y l.charge) (spaceRate π.b) :=
  numerical (h.pairs.trans_le (base_le h v)) (charge_le h v) h.log_rows (space_le h v)
    (t n m ℓ p).posA (positive h v) (account h l a).priceGe

def queryRate (b c d : ℕ) := 12 * rate b c d + 132

theorem single_le (b c d : ℕ) (A : ℕ) :
    stamp A b c d ≤ A * queryRate b c d := by
  unfold stamp queryRate
  exact Nat.mul_le_mul_left _ (by omega)

theorem descent_le (b c d : ℕ) (pos : 0 < A) {h k : ℕ} (le : h ≤ k) (pk : 0 < k) :
    (6*stamp A b c d+66)*(h+1) ≤ A*k * queryRate b c d := by
  have q := Nat.mul_le_mul_left (6*stamp A b c d+66) (show h+1 ≤ k+k by omega)
  have x := Nat.le_mul_of_pos_left k pos
  refine q.trans ?_
  unfold queryRate stamp
  ring_nf at x ⊢
  omega

theorem price (h : Input n m ℓ p) (l : Local R n m) (a : Complete f P n m ℓ p v) :
    let π := account h l a
    π.price ≤ (t n m ℓ p).A * queryRate π.b (f.price π.h) l.charge :=
  single_le _ _ _ _

theorem descent (h : Input n m ℓ p) (l : Local R n m) (a : Complete f P n m ℓ p .short)
    (j : ℕ) (len : j ≤ ℓ) :
    let π := account h l a
    π.descent j ≤ (t n m ℓ p).A*ℓ * queryRate π.b (f.price π.h) l.charge :=
  descent_le _ _ _ (t n m ℓ p).posA len h.positive

end GMP.Queries.Bounds
