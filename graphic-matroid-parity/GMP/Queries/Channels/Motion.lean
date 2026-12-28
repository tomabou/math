import GMP.Queries.Channels.Column
import GMP.Tour.Ordered

/-!
# The motion of the permanent tokens in a short batch

Between consecutive old ranks only the intervening successor
can separate them. This proof does not build a new partition or
search a history at query time.
-/

namespace GMP.Queries.Channels

open Anchor (Cuts Respects Item)
open Keys (Bit)

variable {c L i j k : ℕ} {D : Cuts} {f : ℕ → ℕ} {r : ℕ → Bit}

def Continuous (D : Cuts) (c L : ℕ) (f : ℕ → ℕ) :=
  ∀ i, i+1 < L → ¬ D c (i+1) → f (i+1) = f i+1

theorem locally (a : ∀ i, i+1 < L → ¬ D c (i+1) → r i = r (i+1)) :
    Flat D c L r := by
  have forward : ∀ j < L, ∀ i ≤ j, Respects D c i j → r i = r j := by
    intro y
    induction y with
    | zero =>
      intro _ i h _
      rw [show i = 0 by omega]
    | succ y ih =>
      intro lt i e ok
      by_cases eq : i = y+1
      · rw [eq]
      have clear : ¬ D c (y+1) := fun m => (lt_irrefl _) ((ok _ m).mp (by omega))
      refine (ih (by omega) i (by omega) ?_).trans (a y lt clear)
      intro z h
      have := ok z h
      have ne : z ≠ y+1 := fun u => clear (u ▸ h)
      omega
  intro x hx y hy e
  rcases le_total x y with u|v
  · exact forward _ hy _ u e
  exact (forward _ hx _ v (fun j a => (e j a).symm)).symm

theorem flip_eq (m : f (i+1) = f i+1) (e : f (i+1) = f k ↔ i+1 = k) :
    Tour.cmp false i k + Tour.cmp false (f i) (f k) =
    Tour.cmp false (i+1) k + Tour.cmp false (f (i+1)) (f k) := by
  by_cases a : i+1 = k
  · subst k
    simp [Tour.cmp,m,CharTwo.add_self_eq_zero]
  have n := mt e.mp a
  have u : i < k ↔ i+1 < k := by omega
  have v : f i < f k ↔ f (i+1) < f k := by omega
  simp [Tour.cmp,u,v]

def motion (f : ℕ → ℕ) (ys : List ℕ) (i : ℕ) :=
  contacts [i] ys + contacts [f i] (ys.map f)

theorem motion_flat (m : Continuous D c L f) (p : Tour.Injects L f)
    {ys : List ℕ} (good : ∀ k ∈ ys, k < L) :
    Flat D c L (motion f ys) := by
  apply locally
  intro i hi active
  induction ys with
  | nil => rfl
  | cons k ys ih =>
    rw [List.forall_mem_cons] at good
    specialize ih good.2
    have e : f (i+1) = f k ↔ i+1 = k := ⟨p _ hi _ good.1,congrArg f⟩
    have t := flip_eq (m _ hi active) e
    simp only [motion,contacts,Tour.query,List.map_cons,List.sum_cons] at ih ⊢
    rw [add_add_add_comm,ih]
    conv_rhs => rw [add_add_add_comm]
    apply congrArg (· + _)
    simpa only [Tour.test,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,id]
      using t

end GMP.Queries.Channels
