import FastLDMI.Window.Total.Partner

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} 

namespace Total
open Port
variable {m₀ : V → V} {d₀ U₀ J : Finset V}
variable [DecidableEq K] {W W₁ : H V → Record (H V)} {X : Sheet (H V) K}
  {C : Clerk (H V) K} {κ : ℕ}

variable (w : Departure x t s P Y L d u c θ)
include w

theorem measure (i : H V) :
    let q := augmented x.q c i
    let q₁ := augmented (stage P.mate x d u).q (c-u) i
    (0 < s.stamp i → q₁ = q-u) ∧ q₁ ≤ q+u ∧
      (q₁ = q+u → ¬ 0 < s.stamp i ∧ s.mode i ≠ .off) := by
  have b := w.motion.time.positive
  cases i with
  | inr i =>
    have e := w.valid.input.base.artificial w.scan i
    simp only [augmented,Sum.elim_inr,e,w.stationary,lt_self_iff_false]
    simp
  | inl i =>
    have r : s.mode (inl i) = .off → d.step x.m i = 0 := by
      intro a
      by_cases n : i ∈ t
      · have y := State.has_tag ((w.valid.input.base.terminal_tag w.stopped w.scan n).trans
          (w.artificial i).symm)
        rw [a,w.valid.input.base.artificial w.scan i] at y
        exact (by cases y.1)
      exact (d.step_zero x.m i).mpr ((real_mode w i n).trans a)
    simp only [augmented,Sum.elim_inl,w.active,← Decision.step_neg,stage,Decision.next]
    rcases d.options x.m i with y|y|y <;> rw [y] <;> simp <;> first | omega | grind

theorem after (l : ∀ i, r i < m) (a : ProperMotion P x t d)
    (e : Relay.Results (display x t) (display (stage P.mate x d u) t) s r m
      X.entries z W₁) :
    let E := stage P.mate x d u
    Bound.After (display x t) s X r m (augmented x.q c) (display E t) z W₁
      (augmented E.q (c-u)) := by
  obtain ⟨v,b,h⟩ := e.named
  have f (i : H V) : z.on i ↔ 0 < s.stamp i := by rw [h]; exact w.keys l v i
  refine ⟨e,l,rfl,w.group_all,stationary w,partner w a,same_pin w,?_,?_⟩
  · intro i j k
    have x := (measure w i).1 ((f _).mp k)
    have y := (measure w j).2.1
    omega
  intro i j k h₂
  have z₀ := (measure w i).1 ((f _).mp k)
  have v := (measure w j).2.2 (by omega)
  exact ⟨mt (f j).mp v.1,v.2⟩

end Total

end
end FastLDMI.Gliding
