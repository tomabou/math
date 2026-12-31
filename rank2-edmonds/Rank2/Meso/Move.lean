import Rank2.Meso.Peak
import Rank2.Meso.DelayedSpeed

/-! For one regular displacement request the relevant strips, test the rank increment and retain only its short correction factors. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

variable {Z : ℕ[X]} {E : ℝ}

theorem shift_cost (hr : Room m n p b d w H) (hs : s ≤ m) (he : E ≤ D)
    (ht : (t:ℝ) ≤ E*(width m:ℝ)*(width s:ℝ)^(5/4+ε)) :
    getW 516 d w s+s*7+t ≤ shiftW D ε cost d w m s := by
  have hw : s ≤ steps d s*w := by
    have hi := hr.mul.large
    exact le_trans (by unfold width at hi;omega : s ≤ w)
      (Nat.le_mul_of_pos_left _ (unitSteps d s))
  have hp : t ≤ ⌈D*(width m:ℝ)*(width s:ℝ)^(5/4+ε)⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact ht.trans (le_trans (by gcongr) (Nat.le_ceil _))
  exact Nat.add_le_add (by unfold getW cost;ring_nf;omega) hp

def ServesMove (q : Code (Trial m n p a) (Both Flag (Change m n p s))) (σ : Fin s ↪ Fin m)
    (d w H : ℕ) (D ε : ℝ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (A : Held m n p a K)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K),
    Base g h A L C R → Dense g h L C R →
    ∀ (x y : Fin m → K) (S : Mid m K), Stage.Bounded g h x → Stage.Bounded g h y →
    (∀ i, i ∉ Set.range σ → x i = y i) → Resolves C (scales (y-x)) S →
    ∃ (f : Bool) (F : Change m n p s K), (f = true ↔ L*S*R ≠ 0) ∧
      Meets (q.run (height g) (A,x,y)) (f,F) (shiftW D ε cost d w m s) (P.eval (h+H+m)) ∧
      Applied L C R S σ x y F ∧
      ∀ h₀, Dense g h₀ L C R → Stage.Bounded g h₀ x → Stage.Bounded g h₀ y →
        Low g (P.eval (h₀+H+m)) (Change m n p s) F

theorem realize (hr : Room m n p b d w H) (ha : a ≤ b) (hp : Space c Z P)
    (he : E ≤ D) {q : Code (Input m n p s) (Output m n s)} (hq : Shifts σ q t Z)
    (ht : (t:ℝ) ≤ E*(width m:ℝ)*(width s:ℝ)^(5/4+ε)) :
    ∃ q, ServesMove (m := m) (n := n) (p := p) (a := a) q σ d w H D ε P := by
  obtain ⟨f,hf⟩ := fetch hr ha σ
  refine ⟨moving σ f q,?_⟩
  intro K _ _ g h A L C R hA hd x y S hx hy hw hs
  obtain ⟨T,hr',he'⟩ := strip_resolves hs hw
  obtain ⟨b,hb,hm⟩ := moving_ok hf hq hA hd hx hy hr' he'
  have hi : s ≤ m := by simpa using Fintype.card_le_of_embedding σ
  refine ⟨b,_,hb,hm.weaken (shift_cost hr hi he ht) (hp.total m H h),
    applied hr' he' L R,?_⟩
  intro h₀ hd' hx' hy'
  obtain ⟨_,_,_,hl⟩ := inner hq hd' hx' hy' hr'
  exact hl.mono ((Nat.le_add_left ..).trans (hp.total m H h₀))

end Delay
end Rank2.Meso
