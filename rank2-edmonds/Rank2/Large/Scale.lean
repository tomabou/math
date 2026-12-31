import Rank2.Large.Row

/-! Numerical resolvents of sampled points, charged to a compact
scheme. Only the input row depends on earlier traversal steps. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Scheme
open Matrix Finset Run Code Transfer Pencil

variable {m n b w H D c : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
  {E : Wire} {x : E K} {p : Code E (Point m)} {y : Fin m → K} {u : Scheme n w H D}
  {a : Code E (Mat Unit (Line m))} {q : Code E (Mat (Line m) (Line m))}
  {C : Matrix (Line m) (Line m) K} {A : Matrix Unit (Line m) K}

def scalesOf (p : Code E (Point m)) : Code E (Mat (Line m) (Line m)) :=
  matrix fun i j => if i = j then .atIdx p i.1 else .lit false

theorem scales_ok (u : Scheme n w H D)
    (hp : Meets (p.run (height g) x) y 2 0) (hy : Stage.Bounded g b y) (hb : 2 ≤ b)
    (hm : Fintype.card (Line m) ≤ n) :
    u.Done g b x (scalesOf p) (scales y) 1 := by
  have hh (i j : Line m) :
      Forest.Gives g (if i = j then Code.atIdx p i.1 else .lit false) x
        (scales y i j) 4 b := by
    by_cases h : i = j
    · subst j
      simp only [↓reduceIte,scales,Matrix.diagonal_apply_eq]
      exact ⟨(atIdx_meets _ hp).weaken le_rfl (Nat.zero_le _),hy _⟩
    · simp only [h,↓reduceIte,scales,Matrix.diagonal_apply_ne _ h]
      exact (Forest.Gives.zero _ _).weaken (by decide) hb
  have hs : b ≤ roof n H D b 1 := roof_mono n H D b (Nat.zero_le 1)
  exact ⟨(matrix_meets (f := fun i j => if i = j then Code.atIdx p i.1 else .lit false)
    (M := scales y) (x := x) (fun i j => (hh i j).meets)).weaken
      (by rw [one_mul]; exact (Code.area u.pos hm hm (by decide)).trans u.area) hs,
    fun i j => (hh i j).small.trans hs⟩

def applyAt (u : Scheme n w H D) (a : Code E (Mat Unit (Line m)))
    (q : Code E (Mat (Line m) (Line m))) (p : Code E (Point m)) :=
  u.times a (u.resolvent q (scalesOf p))

def imageB (n H D b : ℕ) := roof n H D b 7
def rowB (n H D b c : ℕ) := c + Row.increment n (imageB n H D b)

theorem applyAt_ok (u : Scheme n w H D)
    (hp : Meets (p.run (height g) x) y 2 0) (hy : Stage.Bounded g b y)
    (hq : Reads g q x C 0 0) (hc : Small g b C)
    (ha : Reads g a x A 0 0) (hh : Row.Short g c A) (hb : 2 ≤ b)
    (hm : Fintype.card (Line m) ≤ n) (hr : regular C (scales y)) :
    Row.Short g (rowB n H D b c) (A * res C (scales y)) ∧
      Reads g (u.applyAt a q p) x (A * res C (scales y)) (8*w)
        (roof n H D (b+c+2) 8) := by
  have hs := resolvent_ok (Done.start u hq hc) (scales_ok u hp hy hb hm) hm (of_regular hr)
  have hi : Fintype.card Unit ≤ n := by rw [Fintype.card_unit]; exact u.pos
  have h₁ : u.Done g (b+c+2) x a A 0 := Done.start u ha (hh.small.mono (by omega))
  have h₂ : u.Done g (b+c+2) x (u.resolvent q (scalesOf p)) (res C (scales y)) 7 :=
    resolvent_ok (Done.start u hq (hc.mono (by omega)))
      (scales_ok u hp (hy.mono (by omega)) (by omega) hm) hm (of_regular hr)
  exact ⟨hh.act hs.expr.2 hm hm,(h₁.mul h₂ hi hm hm).expr.1⟩

end Rank2.Large.Scheme
