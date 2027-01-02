import NR15.Root.DriveAsk

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Drive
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

open Haul
variable {a₀' : Place I F} {p' q' : ℕ} {p₃ q₃ p₄ q₄ k₂ lim : ℕ} {x₂ x₃ : Stroll.Place I F}

variable (f₀ : Setup K h ρ ι χ U W N permit v a₀' a p' q' kit level ε X r k₁)

    (f₂ : Paused K h ρ ι χ U W N permit v kit a b₀ p₀ q₀ lim)
    (f₁ : Route K h ρ ι χ U W N permit v (rate (plan kit)) lim p₀ q₀ b₀ x₁ p₁ q₁)
include f₀
theorem Setup.pause : Paused K h ρ ι χ U W N permit v kit a a 0 0 1 :=
  ⟨.idle f₀.start,by simp [Haul.cost,Stroll.toll],.inl rfl,fun _ _ _ _ _ _ _ t =>
    (Nat.not_lt_zero _ (by rw [f₀.clear] at t;exact t)).elim⟩

include f₂ f₁
theorem Setup.delay (p : x₁.S ≠ ∅)
    (d : Rejected x₁ v) (z : Gate.Settled (panel x₁.c) (ink v x₁.c) mask) :
    Paused K h ρ ι χ U W N permit v kit a x₁ (p₀+p₁) (q₀+q₁) (2*lim) := by
  have k := f₁.path.stop
  refine ⟨f₂.history.trans f₁.path,f₁.fee.trans (Nat.le_mul_of_pos_left _ (by decide)),
    .inr ⟨lim,rfl,f₁.stop.resolve_left p⟩,?_⟩
  intro c' d₁ D s y g j t
  obtain ⟨Ψ,u⟩ := k.clear.stable j t
  exact (u y g).mpr ((u (.refl (f₀.print k) k.rack.packed.layout.short) z).mp (d _ t))

theorem Setup.chosen (y : Reply kit a₀' x₁ v p₂ q₂ P i rep m)
    (p : i ≠ 0 ∨ x₁.S = ∅) :
    ChainEnd K h ρ ι χ U W N permit v kit a x₁ (p₀+p₁) (q₀+q₁) i := by
  rcases y.found.chosen.correct with ⟨rfl,_⟩|⟨j,_,rfl,_,u⟩
  · exact .inl ⟨rfl,p.resolve_left (not_not.mpr rfl)⟩
  refine .inr ⟨_,_,_,_,_,_,j,rfl,f₂,f₁,rfl,rfl,?_⟩
  by_contra! z
  exact f₂.denied ⟨⟨_,_,f₁.path.motion.stride⟩,f₀.print f₁.path.stop⟩
    y.settled _ z P u.sub u.ok

omit f₂ f₁
include f₀
theorem Setup.cover (g : Motion h χ v.1.2 a b₀ p₀ q₀) :
    Haul.cost kit p₀ q₀ ≤ 2^rounds kit := by
  have x := g.drops.plain
  have y := g.drops.ink
  have z := f₀.space.2.1
  have w := f₀.space.2.2
  have b := f₀.rates.frame.big
  let n := Gate.tall (plan kit)
  have r : p₀ ≤ n := by unfold n;omega
  have s : q₀ ≤ n := by unfold n;omega
  apply le_trans _ (cutoff kit)
  change 4*Gate.short (plan kit)*p₀ + n*q₀ ≤ 5*n*n
  have u := Nat.mul_le_mul b r
  have t := Nat.mul_le_mul_left n s
  change Gate.short (plan kit)*p₀ ≤ n*n at u
  rw [mul_assoc 4,mul_assoc 5];omega

include f₂ f₁
theorem Setup.finish (δ : 0 < ε) (sound : TF.Sound F J)
    (z : 2^rounds kit ≤ lim) : x₁.S = ∅ := by
  by_contra r
  have w := f₂.history.trans f₁.path
  have d := w.stop
  have y := f₀.desk.thin w.motion.sub
  obtain ⟨i,u⟩ := d.rack.packed.tip (Nat.pos_of_ne_zero (mt (spent_out d).mp r))
  obtain ⟨b,_,_,e⟩ := Stroll.next d y u sound δ
  have t := (f₀.cover (w.motion.trans e.toMotion)).trans z
  rw [e.info.1,e.info.2] at t
  exact (f₁.stop.resolve_left r).not_ge t

end NR15.Root.Drive
