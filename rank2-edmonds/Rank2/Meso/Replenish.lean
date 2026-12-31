import Rank2.Meso.Inherited
import Rank2.Meso.Splice
import Rank2.Meso.Peak

/-! Refresh a primary cache after a simultaneous movement, retrieving only the set difference. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso.Cache
open Matrix Run Code Pencil Polynomial
open Forest Internal Transfer
open Forest.Stripe

open Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {e f : Finset J}
    {M N : Matrix I J K} {B : ℕ} {P' : ℕ[X]} {q : Handler m n p a}
    {L' : Matrix (Fin n) (Line m) K} {C' : Mid m K} {R' : EntryTable m p K}

abbrev Job (m n p a s : ℕ) (I : Type) (e : Finset J) :=
  Both (Held m n p a) (Readback m n p s I e)

abbrev Refill (m n p a : ℕ) (I J : Type) :=
  ∀ t : Finset J, Code (Held m n p a) (Mat I t)

abbrev Refresh (m n p a s : ℕ) (I : Type) (e f : Finset J) :=
  Code (Job m n p a s I e) (Mat I f)

def renew (v₀ v₁ : Marks J) (o : Update m n p s I J) (u : MM.Product I e (Line s))
    (z : Refill m n p a I J) : Refresh m n p a s I e f :=
  refill f v₀ v₁ (.seq .snd (o.inheritAll e u)) (fun t => .seq .fst (z t))

def refreshW (c d w s t : ℕ) := (142+c)*(steps d s+steps d t)*w

omit [Fintype J] [DecidableEq J] in
theorem price (hr : Room m n p b d w H) (hi : Fintype.card I ≤ reach m)
    (hf : f.card ≤ 8*b) (c s t : ℕ) :
    35*w + (getW 129 d w s + getW c d w t + matCost (Fintype.card I) f.card 4) ≤
      refreshW c d w s t := by
  have h₁ := area (hi.trans hr.mul.large) ((Nat.mul_le_mul hi hf).trans hr.mul.outer)
    (by decide : 4 ≤ 9)
  have h₂ := Nat.le_mul_of_pos_left w (unitSteps d s)
  have h₃ := Nat.le_mul_of_pos_left w (unitSteps d t)
  unfold getW refreshW
  ring_nf at h₂ h₃ ⊢
  omega

def Rates (P P' : ℕ[X]) := ∀ m H h, ∀ s ≤ m, P.eval (h+H+m) + striped m H h +
  Delay.entryH s h ≤ P'.eval (h+H+m)

theorem rates (P : ℕ[X]) : ∃ P' : ℕ[X], Rates P P' := by
  obtain ⟨Q,hQ⟩ := space 0 0
  refine ⟨P+Q,?_⟩
  intro m H h s hs
  rw [Polynomial.eval_add]
  have hu := hQ.entry m H h s (by unfold width;omega)
  omega

variable {o : Update m n p s I J} {u' : MM.Product I e (Line s)}
  {z : Refill m n p a I J} {v₀ v₁ : Marks J}

theorem renew_ok (hr : Room m n p b d w H) (hi : Fintype.card I ≤ reach m)
    (hj : Fintype.card J ≤ reach m)
    (h₀ : v₀.For e w) (h₁ : v₁.For f w)
    (h' : f.card ≤ 8*b) (hs : s ≤ m) (hp : Rates P P')
    (hf : Low g h (Change m n p s) F) (ho : o.Holds g h F M N)
    (hm : Small g h M)
    (hu : Rated u' (reach m) (77*steps d s*w) (steps d s*w) (edge m H))
    (hz : Meets ((z (f \ e)).run (height g) A) (N.submatrix id Subtype.val)
      (getW c d w (Fintype.card (f \ e : Finset J))) (P.eval (h+H+m))) :
    Meets ((renew (f := f) v₀ v₁ o u' z).run (height g) (A,F,M.submatrix id Subtype.val))
      (N.submatrix id Subtype.val) (refreshW c d w s (f \ e).card) (P'.eval (h+H+m)) := by
  let old := M.submatrix id (Subtype.val : e → J)
  have ha : Meets ((Code.fst : Code (Job m n p a s I e) _).run (height g) (A,F,old)) A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hb : Meets ((Code.snd : Code (Job m n p a s I e) _).run (height g) (A,F,old))
      (F,old) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have he := seq_meets hb (Update.inherit_ok hf ho hm hu)
  have hl := seq_meets ha hz
  have ht := refill_ok (N := N) (pull := fun t => .seq .fst (z t))
    h₀ h₁ (hj.trans hr.mul.large) ((Nat.mul_le_mul hj h').trans hr.mul.outer) he hl
  refine ht.weaken ?_ ?_
  · rw [zero_add,zero_add,Fintype.card_coe]
    exact price hr hi h' _ _ _
  · have := hp m H h s hs
    have hb : h ≤ striped m H h := by unfold striped panelH;omega
    omega

end Rank2.Meso.Cache
