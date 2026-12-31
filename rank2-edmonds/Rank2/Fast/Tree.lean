import Rank2.Fast.Packed
import Rank2.Fast.Select

/-! A product tree of fixed-width leaves. The multiplication routine has
a polynomial peak bound. The *output* coefficients of each node have a
much tighter common-denominator bound. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Code

def pr (A : Fin n → Fin c → K) := ∏ i, poly (A i)
def treeH (c n h : ℕ) := (h*c+c+3)*n^2

theorem treeH_mono {n' h' : ℕ} (c : ℕ) (hn : n ≤ n') (hh : h ≤ h') :
    treeH c n h ≤ treeH c n' h' := by unfold treeH; gcongr

theorem treeH_step (c n h : ℕ) :
    treeH c n h + treeH c n h + 2*(c*n) ≤ treeH c (2*n) h := by
  have hn : n ≤ n^2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
  unfold treeH
  have hx := Nat.mul_le_mul_left c hn
  ring_nf at hx ⊢
  omega

def halfRows (A : Fin (2*n) → Fin c → K) (i : Fin 2) := fun j => A (half i j)

theorem pr_halves (A : Fin (2*n) → Fin c → K) :
    pr A = pr (halfRows A 0) * pr (halfRows A 1) := halve _

theorem pr_short (hn : Dyad n) (A : Fin n → Fin c → K) : Short (c*n) (pr A) := by
  revert A
  refine dyadic (X := fun n => ∀ A : Fin n → Fin c → K, Short (c*n) (pr A)) ?_ ?_ hn
  · intro A; simpa [pr] using poly_short (A 0)
  · intro n hn ih A
    rw [pr_halves,show c*(2*n) = c*n+c*n by ring]
    exact (ih _).mul (ih _)

theorem pr_packed (hn : Dyad n) (A : Fin n → Fin c → K)
    (ha : ∀ i j, height g (A i j) ≤ h) : Packed g (treeH c n h) (pr A) := by
  revert A
  refine dyadic (X := fun n => ∀ A : Fin n → Fin c → K, (∀ i j, height g (A i j) ≤ h) →
    Packed g (treeH c n h) (pr A)) ?_ ?_ hn
  · intro A ha
    simp only [pr,Fin.prod_univ_one]
    exact (packed_vec (ha 0)).mono (by simp [treeH]; omega)
  · intro n hn ih A ha
    rw [pr_halves]
    refine ((ih (halfRows A 0) (fun i => ha _)).product
      (ih (halfRows A 1) (fun i => ha _)) ?_).mono (treeH_step c n h)
    rw [two_mul]
    exact (pr_short hn _).mul (pr_short hn _)

abbrev Source (d c n : ℕ) := Both (Point d) (Table (Fin n) (Point c))
abbrev Tree (d c n : ℕ) := Code (Source d c n) (Point (c*n))

def treeBits (P : ℕ[X]) (b c n h : ℕ) := P.eval (b+c*n+(treeH c n h+2))

def Builds (p : Tree d c n) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (A : Fin n → Fin c → K),
    Stage.Alphabet g b z → (∀ i j, height g (A i j) ≤ h) →
    Meets (p.run (height g) (z,A)) (vec (c*n) (pr A)) w (treeBits P b c n h)

def root (d c : ℕ) : Tree d c 1 :=
  (atIdx .snd 0 : Code (Source d c 1) _).seq (cast (Nat.mul_one c).symm)

theorem root_ok (d c : ℕ) (P : ℕ[X]) : Builds (root d c) 2 P := by
  intro K _ _ g b h z A _ _
  have ht : Meets ((atIdx .snd 0 : Code (Source d c 1) _).run (height g) (z,A)) (A 0) 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hh := cast_ok g (Nat.mul_one c).symm (pr A)
  rw [show vec c (pr A) = A 0 by simp [pr]] at hh
  exact (seq_meets ht hh).weaken le_rfl (Nat.zero_le _)

end Rank2.Fast

