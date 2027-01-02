import NR15.Root.HaulBand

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

def meter (c : Canvas F) (d : Diary F) (p q : ℕ) : Gate.Meter :=
  fun _ => ((mass c,Gate.size d.1),4*p,4*q)

def rate (u : Gate.Spec) : Stroll.Rate := (4*Gate.short u,Gate.tall u)

theorem quota_meter :
    Gate.quota u₀ (meter c d₀ p₀ q₀) i = 4*toll (rate u₀) p₀ q₀ := by
  simp [Gate.quota,Gate.usage,meter,Stroll.toll,rate]
  ring
theorem aim_meter :
    Gate.Horizon.aim u₀ (meter c d₀ p₀ q₀) d₀.1 i = 1 + 8*toll (rate u₀) p₀ q₀ := by
  rw [Gate.Horizon.aim,quota_meter];ring

variable (f₁ : Stride m c (Marks.blank c) c' d₀ (2*p₀) q₀)
include f₁

theorem measured :
    Gate.Census.Measured (panel c) (panel c') d₀.1 (meter c' d₀ p₀ q₀) := by
  intro j _ β
  cases β
  · exact (rise_count f₁.flow).trans (by omega : 2*p₀ ≤ 4*p₀)
  exact (rise_black f₁.flow).trans (by omega : 3*q₀ ≤ 4*q₀)

theorem calibrated (t : Gate.Ready (panel c') D d₀.1) :
    Gate.Calibrated (panel c) (panel c') D d₀.1 (meter c' d₀ p₀ q₀) := by
  refine ⟨rfl,rfl,fun _ _ => ⟨f₁.flow.span.bound,le_rfl⟩,fun _ _ => le_rfl,
    fun _ h _ p => t.small _ (p.trans_lt h),?_,?_⟩
  · intro _ _ _ _ k q y
    exact ((Gate.row.mp q).1.not_ge y).elim
  intro j _ β
  cases β
  · have a : Gate.size d₀.1 ≤ 2*p₀ := (f₁.size.trans_eq (Nat.zero_add _))
    have r := band_count f₁.flow
    change (Gate.bandSites (panel c') (mass c) (mass c')).card + (range (Gate.size d₀.1)).card
      ≤ 4*p₀
    rw [card_range];omega
  have a : (darkEnds d₀).card ≤ q₀ := by
    have t := f₁.black
    have q : darkEnds (Marks.blank c) = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ d => Nat.not_lt_zero _ (mem_range.mp (mem_filter.mp d).1))
    rw [q,card_empty,zero_add] at t
    exact t
  exact (Nat.add_le_add (band_black f₁.flow) a).trans (by omega : 3*q₀+q₀ ≤ 4*q₀)

end NR15.Root.Haul
