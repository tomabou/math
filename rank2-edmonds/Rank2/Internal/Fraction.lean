import Rank2.Internal.Grid

/-! Low-degree rational functions on a domain of admissible scalars.
A degree bound applies separately to the numerator and denominator. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Polynomial

variable {K I : Type} [Field K] {D E : K → Prop}
    {n r d : ℕ} {f g : K → K}

def QuotientOn (D : K → Prop) (n : ℕ) (f : K → K) : Prop :=
  ∃ p q : K[X], p.natDegree ≤ n ∧ q.natDegree ≤ n ∧
    ∀ x, D x → eval x q ≠ 0 ∧ eval x p = eval x q * f x

namespace QuotientOn

theorem weaken (h : QuotientOn D n f) (hD : ∀ x, E x → D x) (hn : n ≤ r) :
    QuotientOn E r f := by
  obtain ⟨p,q,hp,hq,he⟩ := h
  exact ⟨p,q,hp.trans hn,hq.trans hn,fun x hx => he x (hD x hx)⟩

theorem mono (h : QuotientOn D n f) (hn : n ≤ r) : QuotientOn D r f :=
  h.weaken (fun _ hx => hx) hn

theorem congr (h : QuotientOn D n f) (he : ∀ x, D x → f x = g x) : QuotientOn D n g := by
  obtain ⟨p,q,hp,hq,h₀⟩ := h
  refine ⟨p,q,hp,hq,?_⟩
  intro x hx
  rw [← he _ hx]
  exact h₀ _ hx

theorem polynomial (p : K[X]) (h : p.natDegree ≤ n) :
    QuotientOn D n (fun x => eval x p) :=
  ⟨p,1,h,by simp,fun x _ => by simp⟩

theorem const (c : K) : QuotientOn D n (fun _ => c) :=
  (polynomial (C c) (by simp)).congr (fun _ _ => by simp)

theorem identity : QuotientOn D 1 id :=
  (polynomial X (by simp)).congr (fun _ _ => by simp)

theorem add (h : QuotientOn D n f) (k : QuotientOn D r g) :
    QuotientOn D (n+r) (fun x => f x + g x) := by
  obtain ⟨p,q,hp,hq,h₀⟩ := h
  obtain ⟨u,v,hu,hv,h₁⟩ := k
  refine ⟨p*v+q*u,q*v,(natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add hp hv)) (natDegree_mul_le.trans (Nat.add_le_add hq hu))),
    natDegree_mul_le.trans (Nat.add_le_add hq hv),?_⟩
  intro x hx
  obtain ⟨hq',he⟩ := h₀ _ hx
  obtain ⟨hv',hf⟩ := h₁ _ hx
  simp only [eval_mul,eval_add,he,hf]
  exact ⟨mul_ne_zero hq' hv',by ring⟩

theorem mul (h : QuotientOn D n f) (k : QuotientOn D r g) :
    QuotientOn D (n+r) (fun x => f x * g x) := by
  obtain ⟨p,q,hp,hq,h₀⟩ := h
  obtain ⟨u,v,hu,hv,h₁⟩ := k
  refine ⟨p*u,q*v,natDegree_mul_le.trans (Nat.add_le_add hp hu),
    natDegree_mul_le.trans (Nat.add_le_add hq hv),?_⟩
  intro x hx
  obtain ⟨hq',he⟩ := h₀ _ hx
  obtain ⟨hv',hf⟩ := h₁ _ hx
  simp only [eval_mul,he,hf]
  exact ⟨mul_ne_zero hq' hv',by ring⟩

theorem neg (h : QuotientOn D n f) : QuotientOn D n (fun x => -f x) := by
  obtain ⟨p,q,hp,hq,h₀⟩ := h
  refine ⟨-p,q,by simpa using hp,hq,?_⟩
  intro x hx
  simpa [eval_neg,mul_neg] using h₀ x hx

theorem inv (h : QuotientOn D n f) (hf : ∀ x, D x → f x ≠ 0) :
    QuotientOn D n (fun x => (f x)⁻¹) := by
  obtain ⟨p,q,hp,hq,h₀⟩ := h
  refine ⟨q,p,hq,hp,?_⟩
  intro x hx
  obtain ⟨hq',he⟩ := h₀ _ hx
  rw [he,mul_inv_cancel_right₀ (hf x hx)]
  exact ⟨mul_ne_zero hq' (hf x hx),rfl⟩

theorem div (h : QuotientOn D n f) (k : QuotientOn D r g) (hg : ∀ x, D x → g x ≠ 0) :
    QuotientOn D (n+r) (fun x => f x / g x) :=
  (h.mul (k.inv hg)).congr (fun _ _ => (div_eq_mul_inv ..).symm)

theorem sum (s : Finset I) {u : I → K → K} (h : ∀ i ∈ s, QuotientOn D n (u i)) :
    QuotientOn D (s.card*n) (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm _ n]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

theorem avoid (h : QuotientOn D n f) {x : K} (hx : D x) (hf : f x ≠ 0) :
    ∃ p : K[X], p.natDegree ≤ n ∧ eval x p ≠ 0 ∧ ∀ y, D y → eval y p ≠ 0 → f y ≠ 0 := by
  obtain ⟨p,q,hp,_,he⟩ := h
  exact ⟨p,hp,by rw [(he _ hx).2]; exact mul_ne_zero (he _ hx).1 hf,
    fun y hy h' hz => h' (by rw [(he _ hy).2,hz,mul_zero])⟩

end QuotientOn
end Rank2.Internal
