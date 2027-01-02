import NR15.Flag.IssuePay
import NR15.Flag.IssueMark

/-! Recover a wire's heavy-ledger position by its persistent name. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Issue
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w r : ℕ}
    {δ : ℝ} {ι : Type} {T : ι → ℝ}


def addresses (v : View F) : Mem ℕ :=
  scatter v.2.1 (dst v) v.2.2 (fun _ => 0)

def keyOf (x : Input F) := addresses (view x)

theorem paid_key {x : ι → Input F} (u : Budget T)
    (h : ∀ i, ((head (x i)).1:ℝ) ≤ T i) : Paid F x (keyOf ∘ x) T := by
  refine (paid_view u h).seq ?_
  exact pay_scatter (a:=view ∘ x) Fixed.var.snd.fst
    (show Fixed F (fun z : View F × ℕ => dst z.1 z.2) by circuit)
    (show Fixed F (fun z : View F × ℕ => z.1.2.2 z.2) by circuit)
    (show Fixed F (fun _ : View F => fun _ : ℕ => 0) by circuit)
    u (fun i => (Nat.cast_le.mpr (short _)).trans (h i))

end NR15.Flag.Issue

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {w : Sequence I F} {tip : J → I} {ord : J → ℕ}
    {pos : J → Fin w.length} {s : I → ℤ}
    {i j n : ℕ} {p r : Fin w.length}
    {x y : I → F} {b t : ℤ}


open Roster
variable {K : Matrix I I F} {h : I → I} {f : I → F}
    {ρ : I → ℕ} {H : Finset I} {χ : I → Bool} {cost : I → ℤ}
    {e : I → ℕ} {a : ℕ} {q : I → I → F}
    {z : Roster.Sheet F} {key : J → ℕ}

namespace Linked
variable [Nonempty J] (l : Linked z e H w tip ord key pos)
    (g : Wires.Honors K h f ρ H e χ cost a w z.2.1 q z.2.2)
    {v : J}
local notation "c" => braid l g
open Issue Wires Numerical
variable {d : Bool} 
local notation "A₀" => (Prod.mk (Roster.board z) (Prod.mk d n))
local notation "B₀" => (Issue.view A₀)
local notation "x₀" => (Issue.stage A₀)



include l g


theorem key_of (u : wants χ e z.2.1 d (tip v)) :
    Issue.keyOf (A₀) (e (tip v)) = key v := by
  obtain ⟨i,h,y,p,_⟩ := l.covers_key g (n:=n) u
  rw [← p,← y]
  exact scatter_on (dest:=dst (B₀)) (f:=(Issue.ord (A₀)).2)
    h (fun _ r e => by rw [l.one_key g h r e])

end Linked
end NR15.Flag.Ordered.TF

