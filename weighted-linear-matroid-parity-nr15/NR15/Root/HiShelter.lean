import NR15.Ridge.Stable
import NR53.RealTrace
import NR53.StackWalk

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Shelter
open NR53.Front NR53.Phys NR53.Skew NR53.Wedge NR15.Ridge
variable {F U H : Type} [Field F] [DecidableEq F] {n k l d t : ℕ}
  [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {x y : Cabinet F}
  {a b : Deck F n} {i j : Fin n}

structure Across (a b : Deck F n) (k : ℕ) : Prop where
  down : ∀ i, high a i ≤ high b i + k
  upto : ∀ i, high b i ≤ high a i + k
  saved : ∀ i d t, k ≤ d → d < high a i → high a i + t = high b i + d →
    point a i d = point b i t ∧ cell (a.pole i) d = cell (b.pole i) t ∧
    ∀ j ∈ zone a d i, high a j + t = high b j + d

theorem away (h : Across a b k) (v : k ≤ d) (_w : d < high a i) :
    ∃ t, high a i + t = high b i + d := by
  have := h.down i
  exact ⟨high b i + d - high a i,by omega⟩

theorem across (w : Front.Walk R x P y) (v : ∀ i, TrueDepth (piles n x i)) :
    Across (deck n x) (deck n y) (leftTime x) := by
  induction w with
  | stop _ _ =>
    refine ⟨fun _ => by omega,fun _ => by omega,?_⟩
    intro i d t _ _ u
    have : t = d := Nat.add_left_cancel u
    subst t
    exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | @step U H _ D R x y P w _ ih =>
    letI : Fintype H := Fintype.ofInjective R.hub (Function.LeftInverse.injective R.own)
    have := w.le
    have h := ih (StepView.next_depth w v)
    have c := both w v
    have e := w.pos
    have f := w.le
    have u (i : Fin n) : high (deck n x) i + swell w i =
        high (deck n (hopBack x)) i + fall w i := c.height i
    constructor
    · intro i
      have q := h.down i
      rw [Look.spent] at q
      have := c.down.one i
      have := u i
      omega
    · intro i
      have q := h.upto i
      rw [Look.spent] at q
      have := c.up.one i
      have := u i
      omega
    intro i d t m r z
    let s := d + swell w i - fall w i
    have e₁ : d + swell w i = s + fall w i := by
      have := c.down.one i; unfold s;omega
    obtain ⟨v₁,v₂,v₃⟩ := preserved (r₀:=stroke w) c (stable w) r e₁
    have g : leftTime (hopBack x) ≤ s := by
      have := c.down.one i;rw [Look.spent];omega
    have h₀ : high (deck n (hopBack x)) i + t = high (deck n y) i + s := by
      have := u i;omega
    obtain ⟨b₁,b₂,b₃⟩ := h.saved i s t g v₁ h₀
    refine ⟨v₂.trans b₁,v₃.trans b₂,?_⟩
    intro j q
    obtain ⟨a₁,a₂⟩ := c.same r.le q
    have p := u j
    rw [a₁,a₂] at p
    have := b₃ j ((c.zone_eq r.le e₁).2.1 ▸ q)
    omega

theorem settled (w : Front.Walk R x P y) (v : ∀ i, TrueDepth (piles n x i))
    (u : leftTime x < high (deck n x) i) : leafPrice n y i = leafPrice n x i := by
  induction w with
  | stop => rfl
  | @step U H _ D R x y P w _ ih =>
    letI : Fintype H := Fintype.ofInjective R.hub (Function.LeftInverse.injective R.own)
    have := w.le
    have c := both w v
    have f := c.height i
    have h : leftTime (hopBack x) < high (deck n (hopBack x)) i := by
      rw [Look.spent]
      have := w.pos
      have := c.down.one i
      omega
    rw [ih (StepView.next_depth w v) h,StepView.quote w,Recording.shift]
    rw [ite_eq_right (fun e => (not_le_of_gt u)
      (show high (deck n x) i ≤ leftTime x by
        change (piles n x i).2.1 ≤ _
        rw [(v i).head.mp e.1]; exact Nat.zero_le _)),add_zero]

end Shelter
end NR15.Root.High
