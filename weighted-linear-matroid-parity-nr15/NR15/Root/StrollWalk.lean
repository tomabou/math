import NR15.Root.StrollTravel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Stroll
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


variable {a b₀ a₁' a₂' : Place I F}

variable {rate : Rate} {look : Look} {b₁ : Bool} {u₀ u₁ : ℕ}

theorem walk (δ : 0 < ε) (sound : TF.Sound F J)
    (w : Good K h ρ ι χ U W N permit v a)
    (y₁ : Cargo.Open K h ρ ι χ W a.S N permit ε X r v)
    (p : toll rate p₀ q₀ ≤ t) :
    ∃ b p₁ q₁, Route K h ρ ι χ U W N permit v rate t p₀ q₀ a b p₁ q₁ ∧
      (stint δ J).Runs ((v,rate,t),span a.c a.d p₀ q₀)
        (span b.c b.d (p₀+p₁) (q₀+q₁))
        (extra v.1.2 b.c + work v.1.2 X p₁ q₁ + 1) := by
  obtain ⟨b,p₁,q₁,y,z⟩ := travel δ sound w y₁ p _ le_rfl
  exact ⟨b,p₁,q₁,y,z.done (h:=h) (by have := w.time;omega)
    ((Nat.le_add_right _ _).trans y.path.motion.drops.plain)⟩

variable (f₁ : March K h ρ ι χ U W N permit v a b₀ p₀ q₀)
include f₁

theorem March.beyond (d : Gate.tests a.d.1 < Gate.tests b₀.d.1)
    (k : barrier v rate t a.c p₁ q₁) : t < toll rate (p₁+p₀) (q₁+q₀) := by
  cases f₁ with
  | idle => exact (lt_irrefl _ d).elim
  | @more _ _ _ p q r s _ y _ =>
    apply k.trans_le
    apply toll_mono
    · rw [←y.info.1];omega
    rw [←y.info.2];omega

theorem March.gone (d : a.S = ∅) : Gate.tests a.d.1 = Gate.tests b₀.d.1 := by
  cases f₁ with
  | idle => rfl
  | more _ y _ =>
    have t := y.drops.plain
    simp [Decay.left,Decay.value,d] at t
    exact (y.pos.ne' t.1).elim

end NR15.Root.Stroll
