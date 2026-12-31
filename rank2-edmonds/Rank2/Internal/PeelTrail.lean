import Rank2.Internal.PeelLast
import Rank2.Internal.PeelMachine

/-! A walk records both its vertex and its assigned row at every
position. A terminal and the preceding occurrence of this terminal
supply the ends of a primitive cycle. -/
set_option autoImplicit false
namespace Rank2.Peel
variable {n : ℕ} {σ f : Map n} {e : Fin n} {G : Graph n}

def destination (G : Graph n) (σ : Map n) : Map n := fun i => G.other i (σ i)

structure Trail (n : ℕ) where
  cut : ℕ
  terminal : Fin n
  point : Map n
  equation : Map n

def draw (σ f : Map n) (e : Fin n) : Trail n :=
  ⟨beginAt f e n,f^[n] e,fun i => f^[i.val] e,fun i => σ (f^[i.val] e)⟩

def trail (G : Graph n) (σ : Map n) (e : Fin n) := draw σ (destination G σ) e

namespace Trail

def atStep (a : Trail n) (k : ℕ) :=
  if hk : k < n then a.point ⟨k,hk⟩ else a.terminal

def rowAt (a : Trail n) (k : ℕ) :=
  if hk : k < n then a.equation ⟨k,hk⟩ else a.terminal

theorem draw_step (σ f : Map n) (e : Fin n) {k : ℕ} (hk : k ≤ n) :
    (draw σ f e).atStep k = f^[k] e := by
  unfold atStep
  split
  · rfl
  · have : k = n := by omega
    subst k
    rfl

theorem draw_row (σ f : Map n) (e : Fin n) {k : ℕ} (hk : k < n) :
    (draw σ f e).rowAt k = σ (f^[k] e) := by
  rw [rowAt,dite_eq_left hk];rfl

theorem cycle (G : Graph n) (σ : Map n) (e : Fin n) :
    let a := trail G σ e
    a.cut < n ∧ a.atStep a.cut = a.terminal ∧
      ∀ i, a.cut < i → i < n → a.atStep i ≠ a.terminal := by
  obtain ⟨hp,he,hs⟩ := primitive (destination G σ) e (n := n) (by simp)
  refine ⟨hp,?_,?_⟩
  · exact (draw_step σ _ e hp.le).trans he
  intro i hi hn hw
  exact hs i hi hn (((draw_step σ _ e hn.le).symm.trans hw).trans he.symm)

end Trail

def partialMap (e : Fin n) (m : Map n) (k : ℕ) : Map n :=
  fun i => if i.val < k then m i else e

theorem partial_zero (e : Fin n) (m : Map n) :
    partialMap e m 0 = fun _ => e := by funext i; simp [partialMap]

theorem partial_end (e : Fin n) (m : Map n) :
    partialMap e m n = m := by funext i; simp [partialMap]

theorem partial_next (e : Fin n) (m : Map n) (k : Fin n) :
    partialMap e m (k.val+1) = Function.update (partialMap e m k.val) k (m k) := by
  funext i
  by_cases h : i = k
  · simp [h,partialMap]
  rw [Function.update_of_ne h]
  simp [partialMap,show i.val < k.val+1 ↔ i.val < k.val by omega]

end Rank2.Peel
