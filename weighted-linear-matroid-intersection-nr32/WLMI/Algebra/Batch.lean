import WLMI.Algebra.MatrixTheorem

/-! # Products with arbitrarily many columns -/
noncomputable section
namespace WLMI.MM
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {m r k n b t : ℕ}

def block (B : Tab K k (b*r)) (l : Fin b) : Tab K k r :=
  fun i j => B i (finProdFinEquiv (l,j))

def stitch (C : Fin b → Tab K m r) : Tab K m (b*r) :=
  fun i j => C (finProdFinEquiv.symm j).1 i (finProdFinEquiv.symm j).2

omit [DecidableEq K] in
theorem stitch_mul (A : Tab K m k) (B : Tab K k (b*r)) :
    stitch (fun l => mul A (block B l)) = mul A B := by
  funext i j
  simp only [stitch,block,mul,Prod.mk.eta,Equiv.apply_symm_apply]

def blockCode : Build K (fun x : (Tab K m k × Tab K k (b*r)) × Fin b =>
    (x.1.1,block x.1.2 x.2)) (6+k*(4+r*50)) := by
  apply limit
  · apply pair
    · scalar
    · apply table
      apply table
      unfold block
      apply Build.read
      · scalar
      · apply packIndex <;> scalar
  · ring_nf; omega

def stitchCode : Build K (fun C : Fin b → Tab K m r => stitch C) (1+m*(4+b*r*50)) := by
  apply limit
  · apply table
    apply table
    unfold stitch
    apply Build.read
    · apply Build.read
      · apply Build.read
        · scalar
        · apply highIndex; scalar
      · scalar
    · apply lowIndex; scalar
  · ring_nf; omega

def batch (P : Product K r r r t) (b : ℕ) :
    Product K r (b*r) r (1+b*(6+r*(4+r*50)+t+3)+(1+r*(4+b*r*50))) :=
  ((table (f := fun x l => mul x.1 (block x.2 l)) (blockCode.seq P)).seq
      stitchCode).equal (fun x => stitch_mul x.1 x.2)

theorem chunks (hr : 0 < r) (hn : r ≤ n) :
    n ≤ (n/r + 1)*r ∧ (n/r + 1)*r ≤ 2*n := by
  rw [add_mul,one_mul]
  constructor
  · have h := Nat.mod_add_div n r
    have h' := Nat.mod_lt n hr
    rw [mul_comm r] at h
    omega
  · have h := Nat.div_mul_le_self n r
    omega

def wideFactor (F : Square) := 1200 + 2*sqFactor F

def wide (F : Square) (hr : 0 < r) (hn : r ≤ n) :
    Product K r n r (wideFactor F * n * r * root r) := by
  obtain ⟨h₁,h₂⟩ := chunks hr hn
  let b := n/r+1
  apply (padProduct le_rfl h₁ le_rfl
    (batch (square F hr le_rfl le_rfl le_rfl) b)).limit
  change b * r ≤ 2*n at h₂
  have h₃ : b ≤ 2*n := (Nat.le_mul_of_pos_right b hr).trans h₂
  have h₄ : 1 ≤ root r := Nat.le_add_left _ _
  have a : 1 ≤ n*r*root r := Nat.mul_pos (Nat.mul_pos (hr.trans_le hn) hr) h₄
  have d : n ≤ n*r*root r :=
    (Nat.le_mul_of_pos_right n hr).trans (Nat.le_mul_of_pos_right _ h₄)
  have e : r*r ≤ n*r*root r :=
    (Nat.mul_le_mul_right r hn).trans (Nat.le_mul_of_pos_right _ h₄)
  have f : b*r*r ≤ 2*(n*r*root r) := by
    calc
      _ ≤ 2*n*r := Nat.mul_le_mul_right _ h₂
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h₄)
  have h : b*(sqFactor F * r * r * root r) ≤ 2*sqFactor F*n*r*root r := by
    calc
      _ = b*r*(sqFactor F*r*root r) := by ring
      _ ≤ 2*n*(sqFactor F*r*root r) := Nat.mul_le_mul_right _ h₂
      _ = _ := by ring
  have g := Nat.le_mul_of_pos_right (n*r) h₄
  change 10 + r * (4 + r * 100) + r * (4 + b * r * 100) + _ + _ ≤ _
  unfold wideFactor
  ring_nf at *
  omega

end WLMI.MM
