import Rank2.Internal.SackEqual

/-! The three identities needed to descend radiality have bounded
degree after clearing denominators. A single fixed number of samples
works in all characteristics, including characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Polynomial
open Rank2.Prime (H gap)

def samples := 481

variable {K I : Type} [Field K] {z : I → K} {n m l : ℕ}
    {a b : K} {f g : I → K} {W : Cells m K} {Y : I → Cells m K}

def At (p q : K[X]) (x y : K) := q.eval x ≠ 0 ∧ p.eval x = y * q.eval x

def Ratio (z : I → K) (n : ℕ) (a : K) (f : I → K) : Prop :=
  ∃ p q : K[X], p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ At p q 0 a ∧ ∀ i, At p q (z i) (f i)

theorem At.mul {p q p' q' : K[X]} {x : K} (h : At p q x a) (h' : At p' q' x b) :
    At (p*p') (q*q') x (a*b) := by
  unfold At
  rw [eval_mul,eval_mul,h.2,h'.2,mul_mul_mul_comm]
  exact ⟨mul_ne_zero h.1 h'.1,rfl⟩

theorem Ratio.mul (h : Ratio z n a f) (h' : Ratio z l b g) :
    Ratio z (n+l) (a*b) (fun i => f i*g i) := by
  obtain ⟨p,q,hp,hq,h₀,he⟩ := h
  obtain ⟨p',q',hp',hq',h₀',he'⟩ := h'
  exact ⟨_,_,natDegree_mul_le.trans (Nat.add_le_add hp hp'),
    natDegree_mul_le.trans (Nat.add_le_add hq hq'),h₀.mul h₀',fun i => (he i).mul (he' i)⟩

theorem Ratio.sq (h : Ratio z n a f) : Ratio z (n+n) (a^2) (fun i => f i^2) := by
  simpa only [pow_two] using h.mul h

theorem Ratio.agree [Fintype I] (h : Ratio z n a f) (h' : Ratio z l b g)
    (hi : Function.Injective z) (hn : n+l < Fintype.card I)
    (hf : ∀ i, f i = g i) : a = b := by
  obtain ⟨p,q,hp,hq,h₀,he⟩ := h
  obtain ⟨p',q',hp',hq',h₀',he'⟩ := h'
  have hz : p*q' - p'*q = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro i
      rw [eval_sub,eval_mul,eval_mul,(he i).2,(he' i).2,hf]
      ring
    · refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (natDegree_mul_le.trans (Nat.add_le_add hp hq')).trans_lt hn
      · exact (natDegree_mul_le.trans (Nat.add_le_add hp' hq)).trans_lt
          ((Nat.add_comm _ _).trans_lt hn)
  have h₁ := congrArg (eval 0) hz
  rw [eval_sub,eval_mul,eval_mul,h₀.2,h₀'.2,eval_zero] at h₁
  apply mul_right_cancel₀ (mul_ne_zero h₀.1 h₀'.1)
  linear_combination h₁

theorem interpolate {Y : Fin samples → Cells m K} {z : Fin samples → K}
    (hi : Function.Injective z)
    (hu : ∀ i j, Ratio z 40 (H W i j) (fun s => H (Y s) i j))
    (hd : ∀ i j, Ratio z 40 (gap W i j) (fun s => gap (Y s) i j)) :
    Equal W Y := by
  have count : Fintype.card (Fin samples) = 481 := Fintype.card_fin _
  constructor
  · intro i j k a b h
    exact ((hu i j).sq.mul (hd k b).sq).agree ((hu k j).sq.mul (hd i a).sq)
      hi (by rw [count]; decide) h
  · intro i j k l a b c d h
    exact (((hu i j).sq.mul (hd k c).sq).mul (hd l d).sq).agree
      (((hu k l).sq.mul (hd i a).sq).mul (hd j b).sq) hi (by rw [count]; decide) h
  · intro i j k l h
    exact ((hu i j).mul (hu k l)).agree ((hu i l).mul (hu k j))
      hi (by rw [count]; decide) h

end Rank2.Internal.Sack
