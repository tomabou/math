import NR15.Root.Stroll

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
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}

variable (w : Rack K h ρ ι χ S U W N permit v R V H₀ e g c p₀ q₀)
    (u : Hall.Last K h ρ S U R V H₀ e i)
include w u
local notation "top" => Role.area (e i)
local notation "R₁" => below e (top) R
local notation "V₁" => below e (top) V
local notation "H₁" => below e (top) H₀
local notation "seen" => support (Pile.last (deck c))

theorem pop_ok (p : tick c + 1 < cap c) :
    Rack K h ρ ι χ (S \ (top)) U W N permit v (R₁) (V₁) (H₁) e g (pop c) p₀ q₀ :=
  ⟨w.packed.drop u p,w.cache⟩

theorem pop_flow : Flow v.1.2 c (pop c) 1 0 :=
  ⟨w.packed.span u,Nat.le_succ _,rfl,le_rfl,Nat.le_succ _,
    by change charge (Display.retire _ _ _) ≤ load c + 3*0
       rw [charge_retire];exact le_rfl⟩

theorem touched_old (m : j ∈ (seen)) : Gate.existsAt (panel c) j (tick c) = true :=
  (w.packed.shot.focus _).mpr (w.packed.support_more u m)

theorem spent_pop : (spent c).card + touched c ≤ (spent (pop c)).card := by
  classical
  have d : Disjoint (spent c) (seen) :=
    disjoint_left.mpr fun _ a b => (mem_filter.mp a).2.1 (touched_old w u b)
  have r : touched c = (seen).card := by
    rw [(w.packed.sorted u).list.1];exact (w.packed.sorted u).list.2
  rw [r,←card_union_of_disjoint d]
  apply card_le_card
  refine union_subset (later (pop_flow w u)) ?_
  intro i b
  have y := touched_old w u b
  have t := (Gate.existsAt_iff.mp y).1
  refine mem_filter.mpr ⟨mem_range.mpr (Gate.row.mp t).1,?_,tick c,Nat.le_succ _,
    ((pop_flow w u).span.past _ le_rfl _).trans y⟩
  intro e
  have z := (Gate.existsAt_iff.mp e).2.2
  change tick c+1 < Gate.expiry (Display.retire (panel c) (Pile.last (deck c)) (tick c)) i at z
  rw [retire_names.2.2.2,ite_eq_left b] at z
  exact lt_irrefl _ z

end NR15.Root.Stroll
