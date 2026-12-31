import Rank2.Fast.Cell
import Rank2.Fast.Dilation

/-! Explicit table restriction and concatenation. These routines count a
handle read plus an index, and a store plus an index for each element. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Code
variable {A B : Wire} {I : Type} [Fintype I]

def fetch (p : Code A (Table I B)) (f : Fin n → I) : Code A (Table (Fin n) B) :=
  .tab fun i => atIdx p (f i)

theorem fetch_ok [DecidableEq K] {x : A K} {p : Code A (Table I B)} {a : I → B K}
    (hp : Meets (p.run (height g) x) a 0 0) (f : Fin n → I) :
    Meets ((fetch p f).run (height g) x) (fun i => a (f i)) (n*4) 0 := by
  simpa only [fetch,Fintype.card_fin] using Code.tab_meets (fun i => atIdx_meets (f i) hp)

def half (i : Fin 2) (j : Fin n) : Fin (2*n) := finProdFinEquiv (i,j)

theorem halve {α : Type} [CommMonoid α] (f : Fin (2*n) → α) :
    (∏ j, f j) = (∏ j, f (half 0 j)) * (∏ j, f (half 1 j)) := by
  rw [← Equiv.prod_comp finProdFinEquiv,Fintype.prod_prod_type,Fin.prod_univ_two]
  rfl

def stitch (B : Wire) (n : ℕ) : Code (Table (Fin 2) (Table (Fin n) B))
    (Table (Fin (2*n)) B) :=
  .tab fun i => atIdx (atIdx .arg (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

theorem stitch_ok [DecidableEq K] (g : Gauge K) (B : Wire) (x : Fin (2*n) → B K) :
    Meets ((stitch B n).run (height g) (fun i j => x (half i j))) x (2*n*6) 0 := by
  unfold stitch
  rw [show 2*n*6 = Fintype.card (Fin (2*n)) * (4+2) by rw [Fintype.card_fin]]
  apply Code.tab_meets
  intro i
  refine ⟨?_,le_rfl,le_rfl⟩
  change x (finProdFinEquiv (finProdFinEquiv.symm i)) = x i
  rw [Equiv.apply_symm_apply]

def grow {m : ℕ} (hm : 0 < n) (i : Fin m) : Fin n :=
  if h : i.val < n then ⟨i.val,h⟩ else ⟨0,hm⟩

theorem grow_first (hm : 0 < n) (hn : n ≤ m) (i : Fin n) :
    grow hm (i.castLE hn) = i := by simp [grow,i.isLt]

def cast (e : n = m) : Code (Point n) (Point m) := by subst m; exact .arg

theorem cast_ok [DecidableEq K] (g : Gauge K) (e : n = m) (p : K[X]) :
    Meets ((cast e).run (height g) (vec n p)) (vec m p) 0 0 := by
  subst m
  exact ⟨rfl,le_rfl,le_rfl⟩

end Rank2.Fast

