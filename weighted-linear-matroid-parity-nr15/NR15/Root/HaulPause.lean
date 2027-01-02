import NR15.Root.HaulEffect

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Haul
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo Marks
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}


variable {a b₀ a₁' a₂' : Stroll.Place I F}

open Stroll WP.Wire
variable {kit : Gate.Track.Kit} {level : Gate.Track.Level} {u₀ : Gate.Spec}
    {cache cache' : Gate.Track.Cache F} {rep : Gate.Horizon.Report F}
    {D' : Port.Factors F} {β : Bool}

open Gate.Track
variable {k₁ : ℕ} {ω₁ : ℝ} {x₁ : Stroll.Place I F}

variable {p₃ q₃ p₄ q₄ k₂ lim : ℕ} {x₂ x₃ : Stroll.Place I F}

def cost (kit : Kit) := Stroll.toll (rate (plan kit))
structure Paused (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ) (χ : I → Bool)
    (U W : Finset I) (N : ℕ) (permit : ℕ → Finset I → Prop)
    (v : Desk F) (kit : Kit) (a b : Place I F) (p q lim : ℕ) : Prop where
  history : March K h ρ ι χ U W N permit v a b p q
  bounded : cost kit p q ≤ lim
  low : lim = 1 ∨ ∃ t, lim = 2*t ∧ barrier v (rate (plan kit)) t b.c p q
  denied : ∀ ⦃c' d₁ D mask⦄,
    WindowAt K W ι χ v.1.2 b.c c' b.d d₁ D → Gate.Settled (panel c') D mask →
      ∀ j < Gate.tests b.d.1, Gate.denied (panel c') D d₁.1 j

variable (f₀ : Initial K h ρ ι χ U W N permit v a kit level ε X r k₁)
include f₀
theorem Initial.pause : Paused K h ρ ι χ U W N permit v kit a a 0 0 1 :=
  ⟨.idle f₀.start,by simp [cost,Stroll.toll],.inl rfl,fun _ _ _ _ _ _ _ t =>
    (Nat.not_lt_zero _ (by rw [f₀.clean.1] at t;exact t)).elim⟩

variable (f₂ : Paused K h ρ ι χ U W N permit v kit a b₀ p₀ q₀ lim)
    (f₁ : Route K h ρ ι χ U W N permit v (rate (plan kit)) lim p₀ q₀ b₀ x₁ p₁ q₁)
include f₂ f₁
theorem Paused.advance (p : x₁.S ≠ ∅)
    (d : Rejected x₁ v) (z : Gate.Settled (panel x₁.c) (ink v x₁.c) mask) :
    Paused K h ρ ι χ U W N permit v kit a x₁ (p₀+p₁) (q₀+q₁) (2*lim) := by
  have k := f₁.path.stop
  refine ⟨f₂.history.trans f₁.path,f₁.fee.trans (Nat.le_mul_of_pos_left _ (by decide)),
    .inr ⟨lim,rfl,f₁.stop.resolve_left p⟩,?_⟩
  intro c' d₁ D s y g j t
  obtain ⟨Ψ,u⟩ := k.clear.stable j t
  exact (u y g).mpr ((u (.refl (f₀.print k) k.rack.packed.layout.short) z).mp (d _ t))

omit f₀ f₁ in
theorem Paused.beyond (q : March K h ρ ι χ U W N permit v b₀ x₁ p₁ q₁)
    (j : Gate.tests b₀.d.1 < Gate.tests x₁.d.1) :
    lim ≤ 1 + 2*cost kit (p₀+p₁) (q₀+q₁) := by
  rcases f₂.low with rfl|⟨t,rfl,u⟩
  · omega
  unfold cost
  have := q.beyond j u
  omega

end NR15.Root.Haul
