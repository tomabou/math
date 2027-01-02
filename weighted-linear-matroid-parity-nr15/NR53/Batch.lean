import NR53.Shortest
import NR53.Cubic

/-! O.2–O.3. Batch sizes and the dimensions required by the short-pass
procedure. The same phase is used for the width bound and the new basis. -/
set_option autoImplicit false
namespace NR53.Ordinary
open Finset
variable {M P d v : ℕ}

def size (P d : ℕ) := max 1 (P/d)

theorem size_pos (P d : ℕ) : 0 < size P d := le_max_left 1 (P/d)

theorem size_le (hp : 0 < P) (d : ℕ) : size P d ≤ P :=
  max_le hp (Nat.div_le_self _ _)

theorem twice (P : ℕ) (hd : 0 < d) : P ≤ 2*d*size P d := by
  have e := Nat.lt_mul_div_succ P hd
  have g : P/d+1 ≤ size P d * 2 := by unfold size; omega
  calc
    P ≤ d*(P/d+1) := e.le
    _ ≤ d*(size P d * 2) := Nat.mul_le_mul_left _ g
    _ = _ := by ring

theorem full (P : ℕ) (hd : 0 < d) (hv : size P d ^ 2 ≤ v) :
    P*size P d ≤ 2*(v*(d+1)) := by
  calc
    _ ≤ 2*d*size P d*size P d := Nat.mul_le_mul_right _ (twice P hd)
    _ = 2*(size P d ^ 2*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hv (by omega))

theorem dimensions (hd : 0 < d) (h : 2 ≤ size (cubefloor M) d) :
    let b := size (cubefloor M) d
    b = cubefloor M/d ∧ b^3 ≤ M ∧ d*b^2 ≤ cubefloor M ^ 2 ∧
      d*b^2 ≤ M ∧ d < roof M ∧ (b^2)^2 ≤ M*b := by
  let P := cubefloor M
  let b := size P d
  have eq : b = P/d := by unfold b P size; unfold size at h; omega
  have a : d*b ≤ P := by rw [eq]; exact Nat.mul_div_le _ _
  have bP : b ≤ P := by rw [eq]; exact Nat.div_le_self _ _
  have small : d < P := by
    have t := (Nat.mul_le_mul_left d h).trans a
    omega
  have c : b^3 ≤ M := (Nat.pow_le_pow_left bP _).trans (cubic_le M)
  have w : d*b^2 ≤ P^2 := by rw [pow_two,pow_two,← mul_assoc]; exact Nat.mul_le_mul a bP
  refine ⟨eq,c,w,w.trans (cubic_sq M),small.trans_le ?_,?_⟩
  · by_contra! bad
    have t := (cubic_sq M).trans (roof_sq M)
    rw [pow_two] at t
    exact (not_lt_of_ge t) (Nat.mul_self_lt_mul_self bad)
  · exact le_trans (le_of_eq (by ring : (b^2)^2 = b^3*b)) (Nat.mul_le_mul_right _ c)

variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K H : Selection p} {S T U : Selection r}

/-- A witness for one positive block of a shortest-length run. -/
structure Window (A : Mat F r p) (J : Selection p) (S : Selection r)
    (K : Selection p) (T : Selection r) (d v : ℕ) : Prop where
  pos : 0 < d
  count : 0 < v
  shortest : Lower A J S d
  chain : ∃ q, Path A J S K T q ∧ (∀ x ∈ q, x.card = d) ∧ q.length = v

namespace Window

theorem single (x : Completed A J S) (step : Augment A J S K T)
    (lo : Lower A J S (distance J K)) : Window A J S K T (distance J K) 1 := by
  have := step.length x
  exact ⟨by omega,by decide,lo,_,Path.step (.start x) step,by simp [card_diff],rfl⟩

theorem ends (w : Window A J S K T d v) :
    Completed A J S ∧ Completed A K T ∧ K.card = J.card+v ∧ T ⊆ S ∧ T.card+2*v = S.card := by
  obtain ⟨q,h,_,rfl⟩ := w.chain
  exact h.ends

theorem distance_eq (w : Window A J S K T d v) : distance J K = v*d := by
  obtain ⟨q,h,same,rfl⟩ := w.chain
  exact (h.same_length w.shortest same).1

theorem width (w : Window A J S K T d v) :
    2*(J \ K).card + (S \ T).card = v*(d+1) ∧
    2*(K \ J).card = v*(d+1) ∧ v*(d+1) ≤ r := by
  have h := w.distance_eq
  obtain ⟨_,y,e,s,t⟩ := w.ends
  have := card_sdiff_add_card_inter J K
  have g := card_sdiff_add_card_inter K J
  rw [inter_comm K J] at g
  have := card_sdiff_add_card_eq_card s
  have := y.free.card_le
  rw [Nat.mul_add,Nat.mul_one]
  unfold distance at h
  omega

theorem persists (w : Window A J S K T d v) : Lower A K T d := by
  obtain ⟨q,h,same,_⟩ := w.chain
  intro H U a
  have := h.reuse w.shortest same a
  omega

end Window
end NR53.Ordinary
