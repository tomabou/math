import Rank2.Internal.Grid

/-! Combining finitely many one-variable restrictions. A chosen value
may avoid the exceptional polynomial even if some of the implications
are vacuous on the whole field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Polynomial

variable {K I : Type} [Field K] {f g : K → Prop}
  {p : K[X]} {x : K} {n r d : ℕ}

def Guard (f : K → Prop) (n : ℕ) : Prop :=
  ∃ p : K[X], p.natDegree ≤ n ∧ p ≠ 0 ∧ ∀ x, eval x p ≠ 0 → f x

namespace Guard

theorem yes (h : ∀ x, f x) : Guard f n :=
  ⟨1,by simp,one_ne_zero,fun x _ => h x⟩

theorem mono (h : Guard f n) (d : n ≤ r) : Guard f r := by
  obtain ⟨p,hp,hn,he⟩ := h
  exact ⟨p,hp.trans d,hn,he⟩

theorem of_sample (hp : p.natDegree ≤ n) (hn : eval x p ≠ 0) :
    Guard (fun y => eval y p ≠ 0) n :=
  ⟨p,hp,fun e => hn (by rw [e,eval_zero]),fun _ h => h⟩

theorem preserve (hp : p.natDegree ≤ n) (x : K) :
    Guard (fun y => eval x p ≠ 0 → eval y p ≠ 0) n := by
  by_cases h : eval x p ≠ 0
  · obtain ⟨q,hq,h₀,he⟩ := of_sample hp h
    exact ⟨q,hq,h₀,fun y hy _ => he y hy⟩
  · exact yes (fun _ hx => (h hx).elim)

theorem band (h : Guard f n) (k : Guard g r) :
    Guard (fun y => f y ∧ g y) (n+r) := by
  obtain ⟨p,hp,h₀,he⟩ := h
  obtain ⟨q,hq,h₁,ha⟩ := k
  refine ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),mul_ne_zero h₀ h₁,?_⟩
  intro y hy
  rw [eval_mul] at hy
  exact ⟨he _ (left_ne_zero_of_mul hy),ha _ (right_ne_zero_of_mul hy)⟩

theorem imp (h : Guard f n) (he : ∀ y, f y → g y) : Guard g n := by
  obtain ⟨p,hp,h₀,ha⟩ := h
  exact ⟨p,hp,h₀,fun y hy => he _ (ha y hy)⟩

theorem every [Fintype I] {a : I → K → Prop} (h : ∀ i : I, Guard (a i) n) :
    Guard (fun y => ∀ i, a i y) (Fintype.card I*n) := by
  classical
  unfold Guard at h
  choose p hd hn he using h
  refine ⟨∏ i, p i,?_,Finset.prod_ne_zero_iff.mpr (fun i _ => hn i),?_⟩
  · apply (natDegree_prod_le _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  · intro y hy i
    rw [eval_prod] at hy
    exact he _ _ (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ _))

theorem choose (h : Guard f n) {z : Fin d → K} (hz : Function.Injective z) (hd : n < d) :
    ∃ i : Fin d, f (z i) := by
  obtain ⟨p,hp,h₀,he⟩ := h
  by_contra! hh
  exact h₀ (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hz
    (fun i => by_contra (fun hn => hh _ (he _ hn))) (by rw [Fintype.card_fin]; exact hp.trans_lt hd))

end Guard
end Rank2.Internal
