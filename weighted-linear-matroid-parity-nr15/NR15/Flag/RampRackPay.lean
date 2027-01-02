import NR15.Flag.RampRack
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ramp
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Root NR15.Tier Station Station.Menu
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m M n t i j k l h r o e L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {U : Type} {Y : Publication F N (Fin m)} {τ : Reprice.Task U N} {f : Fin m → U}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} {alt : NR53.Skew.Alt A}
    {a b : Chamber.Cell F N m} {V : Page F} {D : Stroke F N}
    {B C : Station.Node F N}

variable {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Stroke F N}
    {W : Mem (Page F)}

open Ridge
variable {X Y₀ : Debt.Rule} {α β M₀ : ℕ}
    {T T' : Tape F} {T₁ : ℕ → Station.Node F N} {D₁ : ℕ → Stroke F N}
    {δ : ℝ}

variable {a₀ a₁ b₀ b₁ ξ ξ₁ : Mix.Shelf} {H P Q : Mix.Reg F N}
    {G : Grid F} {B₀ : Mix.Form F N}

namespace Rack
open Mix
variable {B' : Mem (Mix.Reg F N)} {U' : Mem Ids × Mem Ids} {c : Bool}
    {ι : Type} {Z : ι → ℝ}

variable {w : ι → Span}

theorem batch_paid (c : Bool) (b : Budget Z) (l₀ : ∀ i, ((w i).2.2:ℝ) ≤ Z i) :
    Paid F w (fun i => batch (w i) c) Z := by
  have y := Fixed.var (F:=F) (X:=Span)
  have a := (y.snd.snd.paid w b).pair (y.snd.snd.payTab (.num 0)
    (show Fixed F (fun z : Span × ℕ => z.1.2.1+z.2) by circuit) w b l₀)
  cases c
  · exact a.pair ((y.paid w b).fst.fst)
  exact a.pair ((y.paid w b).fst.snd)

theorem paid (b : Budget Z) (g : ∀ i c, ((Mix.tally (batch (w i) c)):ℝ) ≤ Z i) :
    Paid F w (unionAt ∘ w) Z := by
  have p : ∀ i, ((w i).2.2:ℝ) ≤ Z i := by
    intro i
    apply le_trans _ (g i false)
    rw [Mix.tally_eq]
    exact Nat.cast_le.mpr (Nat.le_add_left _ _)
  have h (c : Bool) := (batch_paid (F:=F) c b p).seq
    (Mix.combine_paid b (u:=fun i => batch (w i) c) (fun i => g i c))
  exact (h false).pair (h true)

end Rack
end NR15.Flag.Aux.Ramp
