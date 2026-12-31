import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Iterate

/-!
A functional walk of n steps on n vertices always ends on a cycle.
The most recent earlier occurrence of the endpoint gives an exact
primitive period. Its index is obtained by one overwrite per step.
-/
set_option autoImplicit false
namespace Rank2.Peel
variable {I : Type} [DecidableEq I] {n j k : ℕ}

def recent (f : I → I) (e : I) : ℕ → I → ℕ
  | 0 => fun _ => 0
  | k+1 => Function.update (recent f e k) (f^[k] e) k

def beginAt (f : I → I) (e : I) (n : ℕ) := recent f e n (f^[n] e)

theorem seen {f : I → I} {e x : I} (hj : j < k) (he : f^[j] e = x) :
    let p := recent f e k x
    j ≤ p ∧ p < k ∧ f^[p] e = x := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hx : x = f^[k] e
    · simp [recent,hx,Nat.le_of_lt_succ hj]
    have h : j < k := lt_of_le_of_ne (Nat.le_of_lt_succ hj)
      (fun hk => hx (by rw [← hk,he]))
    simpa only [recent,Function.update_of_ne hx] using
      (show j ≤ recent f e k x ∧ recent f e k x < k+1 ∧ f^[recent f e k x] e = x from
        ⟨(ih h).1,Nat.lt_succ_of_lt (ih h).2.1,(ih h).2.2⟩)

omit [DecidableEq I] in
theorem occurs [Fintype I] (f : I → I) (e : I) (h : Fintype.card I ≤ n) :
    ∃ j < n, f^[j] e = f^[n] e := by
  obtain ⟨a,b,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n+1) => f^[i.val] e) (by simp;omega)
  have h₀ : ∃ i j : ℕ, i < j ∧ j ≤ n ∧ f^[i] e = f^[j] e := by
    rcases lt_or_gt_of_ne hn with h'|h'
    · exact ⟨a.val,b.val,h',by omega,he⟩
    exact ⟨b.val,a.val,h',by omega,he.symm⟩
  obtain ⟨i,j,hij,hj,he⟩ := h₀
  refine ⟨n-j+i,by omega,?_⟩
  rw [Function.iterate_add_apply,he,←Function.iterate_add_apply,Nat.sub_add_cancel hj]

theorem primitive [Fintype I] (f : I → I) (e : I) (h : Fintype.card I ≤ n) :
    let p := beginAt f e n
    p < n ∧ f^[p] e = f^[n] e ∧
      ∀ i, p < i → i < n → f^[i] e ≠ f^[p] e := by
  obtain ⟨j,hj,he⟩ := occurs f e h
  obtain ⟨_,hp,ht⟩ := seen hj he
  exact ⟨hp,ht,fun i hi hn he' => not_le_of_gt hi (seen hn (he'.trans ht)).1⟩

end Rank2.Peel
