import Rank2.Stage

/-! Chaining gap reductions without observing the symbolic gap. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Polynomial Run

theorem eval_mono (P : ℕ[X]) : Monotone (fun x : ℕ => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q ih hg =>
    intro i j h
    simp only [eval_add]
    exact Nat.add_le_add (ih h) (hg h)
  | monomial n a =>
    intro i j h
    simp only [eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem Poly.eval {α : Type} {L f : α → ℕ} (P : ℕ[X]) (hf : Poly L f) :
    Poly L (fun i => P.eval (f i)) := by
  obtain ⟨Q,hq⟩ := hf
  exact ⟨P.comp Q, fun i => by rw [eval_comp]; exact eval_mono P (hq i)⟩

namespace Stage
variable {d n p m i j k w v : ℕ} {P Q : ℕ[X]} {K : Type} [Field K] {g : Gauge K}
    {a : Stage d n p m} {b : Stage d n p m} {x y z : ℕ → ℕ} {e : ℝ}

theorem Bounded.mono {h r : ℕ} {t : Fin m → K} (ha : Bounded g h t) (hb : h ≤ r) :
    Bounded g r t := fun i => (ha i).trans hb

def chain (a b : Stage d n p m) : Stage d n p m :=
  a.keep (.seq
    (.pair (.seq .fst .fst) (.pair (.seq .fst (.seq .snd .fst))
      (.pair (.seq .fst (.seq .snd (.seq .snd .fst))) .snd))) b)

def combined (P Q : ℕ[X]) := P + Q + Q.comp (X + P)

theorem Achieves.chain (ha : Achieves a i j w P) (hb : Achieves b j k v Q) :
    Achieves (Stage.chain a b) i k (w+v) (combined P Q) := by
  intro K _ _ g r h z M s t hz hM ht hi
  obtain ⟨u,hr,hu,hj⟩ := ha K g r h z M s t hz hM ht hi
  obtain ⟨u',hr',hu',hk⟩ := hb K g r _ z M s u hz hM hu hj
  refine ⟨u',?_,hu'.mono ?_,hk⟩
  · unfold Stage.chain
    have hl := eval_mono P (Nat.le_add_right (r+d+m) h)
    have hv : r+d+m+(h+P.eval (r+d+m)) ≤ r+d+m+h + P.eval (r+d+m+h) := by
      dsimp at hl
      omega
    have hw := eval_mono Q hv
    dsimp only at hw
    simp only [Code.run,Meets,bind_val,bind_work,bind_peak,Run.pure,hr.1,
      add_zero,zero_add,max_self,Nat.zero_max,hr'.1,combined,eval_add,eval_comp,eval_X,true_and]
    exact ⟨Nat.add_le_add hr.2.1 hr'.2.1,
      max_le (hr.2.2.trans (by omega)) (hr'.2.2.trans (by omega))⟩
  · simp only [combined,eval_add]
    omega

theorem Speed.chain (ha : Speed x y e) (hb : Speed y z e) : Speed x z e := by
  obtain ⟨u,D,P,hD,hp⟩ := ha
  obtain ⟨v,E,Q,hE,hq⟩ := hb
  refine ⟨max u v,D+E,combined P Q,by positivity,?_⟩
  intro d n p m hs
  obtain ⟨a,w,ha,hw⟩ := hp d n p m
    ⟨hs.1,hs.2.1,(Nat.mul_le_mul_right _ (le_max_left _ _)).trans hs.2.2⟩
  obtain ⟨b,t,hb,ht⟩ := hq d n p m
    ⟨hs.1,hs.2.1,(Nat.mul_le_mul_right _ (le_max_right _ _)).trans hs.2.2⟩
  refine ⟨_,_,ha.chain hb,?_⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add hw ht

def Main (ε : ℝ) := Speed (fun m => 2*m) (fun _ => 0) (599/200 + ε)

theorem main {ε : ℝ} (hb : Batch ε) (hl : Local ε) (hm : Middle ε) : Main ε := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC⟩ := hl B
  exact (hB.chain hC).chain (hm C)

end Stage
end Rank2
