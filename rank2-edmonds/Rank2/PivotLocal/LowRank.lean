import Rank2.PivotLocal.Kernel

/-! Expand a displacement through its small support and the final pivot through its selected rows and columns. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {m n p d s N w H G v t r b h k : ℕ}
  {I J A B E F K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B]
  [DecidableEq E] [DecidableEq F] {g : Gauge K}
  {D : Instance m I J K} {W : Finset (Line m)} {Y : Finset I} {Z : Finset J}
  {x y : Fin m → K} {v₀ : Data n p m K} {z : Fin d → K}
  {u : Kernel N s w H G} {V : Wire} {ξ : V K}

namespace Kernel
variable {p₀ : Code V (Point m)} {a : Code V (Mat I (Line m))}
    {b₀ : Code V (Mat (Line m) J)} {l : Code V (Mat E J)} {r₀ : Code V (Mat I F)}
    {L : Matrix I (Line m) K} {R : Matrix (Line m) J K}
    {P : Matrix E J K} {R₀ : Matrix I F K} {i j : ℕ}

theorem scales (u : Kernel N s w H G) (hp : Meets (p₀.run (height g) ξ) x 0 0)
    (hx : Stage.Bounded g b x) (hb : 2 ≤ b) (hm : Fintype.card (Line m) ≤ N) :
    u.Done g b ξ (scalesOf p₀) (Pencil.scales x) 1 := by
  have hh (i j : Line m) :
      Forest.Gives g (if i = j then Code.atIdx p₀ i.1 else .lit false) ξ
        (Pencil.scales x i j) 4 b := by
    by_cases h : i = j
    · subst j
      simp only [↓reduceIte,Pencil.scales,Matrix.diagonal_apply_eq]
      exact ⟨(atIdx_meets _ hp).weaken (by decide) (Nat.zero_le _),hx _⟩
    · simp only [h,↓reduceIte,Pencil.scales,Matrix.diagonal_apply_ne _ h]
      exact (Forest.Gives.zero _ _).weaken (by decide) hb
  have hs : b ≤ roof N H G b 1 := roof_mono N H G b (Nat.zero_le 1)
  exact ⟨(matrix_meets (f := fun i j => if i = j then Code.atIdx p₀ i.1 else .lit false)
    (M := Pencil.scales x) (x := ξ) (fun i j => (hh i j).meets)).weaken
      (by rw [one_mul]; exact (Code.area u.pos hm hm (by decide)).trans u.area) hs,
    fun i j => (hh i j).2.trans hs⟩

def rows (S : Finset I) (p : Code V (Mat I J)) :=
  p.seq (Code.getRows ((↑) : S → I) id)

def cols (S : Finset J) (p : Code V (Mat I J)) :=
  p.seq (Code.getRows id ((↑) : S → J))

omit [DecidableEq I] [DecidableEq J] in
theorem Done.rows {A : Matrix I J K} {p : Code V (Mat I J)}
    (ha : u.Done g b ξ p A i) (hs : Fintype.card Y ≤ N) (hj : Fintype.card J ≤ N) :
    u.Done g b ξ (Kernel.rows Y p) (A.submatrix ((↑) : Y → I) id) (i+1) :=
  ha.take hs hj

omit [DecidableEq I] [DecidableEq J] in
theorem Done.cols {A : Matrix I J K} {p : Code V (Mat I J)}
    (ha : u.Done g b ξ p A i) (hi : Fintype.card I ≤ N) (hs : Fintype.card Z ≤ N) :
    u.Done g b ξ (Kernel.cols Z p) (pick A Z) (i+1) :=
  ha.take hi hs

variable [Online.Address I] [Online.Address J]

def act (u : Kernel N s w H G) (W : Finset (Line m))
    (a : Code V (Mat I (Line m))) (p : Code V (Mat W W)) (b₀ : Code V (Mat (Line m) J)) :=
  u.times (u.times (Kernel.cols W a) p) (Kernel.rows W b₀)

omit [DecidableEq I] [DecidableEq J] in
theorem act_ok {S : Matrix (Line m) (Line m) K} {p : Code V (Mat W W)}
    (ha : u.Done g b ξ a L 0) (hp : u.Done g b ξ p (sectionM S W) 10)
    (hb : u.Done g b ξ b₀ R 0) (hS : Supported W S)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) (hw : Fintype.card W ≤ s) :
    u.Done g b ξ (u.act W a p b₀) (L*S*R) 14 := by
  have hw' := hw.trans u.small
  rw [compact hS,axes_mul]
  exact ((ha.cols hi hw').mul hp hi hw hw').mul (hb.rows hw' hj) hi hw hj

variable [Online.Address E] [Online.Address F]

def pull (u : Kernel N s w H G) (Y : Finset I) (Z : Finset J)
    (l : Code V (Mat E J)) (p : Code V (Mat Z Y)) (r : Code V (Mat I F)) :=
  u.times (u.times (Kernel.cols Z l) p) (Kernel.rows Y r)

omit [DecidableEq E] [DecidableEq F] in
theorem pull_ok {Q : Matrix Z Y K} {p : Code V (Mat Z Y)}
    (hl : u.Done g b ξ l P i) (hp : u.Done g b ξ p Q 16)
    (hr : u.Done g b ξ r₀ R₀ j)
    (hi : Fintype.card E ≤ N) (hj : Fintype.card F ≤ N)
    (hy : Fintype.card Y ≤ s) (hz : Fintype.card Z ≤ s) :
    u.Done g b ξ (u.pull Y Z l p r₀) (P * raise Y Z Q * R₀) (i+1+16+1+(j+1)+1) := by
  have hy' := hy.trans u.small
  have hz' := hz.trans u.small
  have he : P * raise Y Z Q * R₀ = pick P Z * Q * (axes K Y * R₀) := by
    rw [← pick_eq,raise]
    simp only [Matrix.mul_assoc]
  rw [he,axes_mul]
  exact ((hl.cols hi hz').mul hp hi hz hy').mul (hr.rows hy' hj) hi hy hj

end Kernel
end Rank2.PivotLocal
