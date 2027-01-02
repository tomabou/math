import NR15.Root.StrollGrow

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

theorem travel (δ : 0 < ε) (sound : TF.Sound F J)
    (w : Good K h ρ ι χ U W N permit v a)
    (y₁ : Cargo.Open K h ρ ι χ W a.S N permit ε X r v)
    (p : toll rate p₀ q₀ ≤ t)
    (n : ℕ) (fuel : Decay.left h a.S a.V a.e ≤ n) :
    ∃ b p₁ q₁, Route K h ρ ι χ U W N permit v rate t p₀ q₀ a b p₁ q₁ ∧
      Reached δ J v rate t X p₀ q₀ a b p₁ q₁ := by
  induction n using Nat.strong_induction_on generalizing a p₀ q₀ with
  | h n ih =>
    rcases Nat.eq_zero_or_pos (deck a.c).1.1 with f|f
    · exact ⟨a,0,0,⟨.idle w,p,.inl (w.rack.packed.stop f)⟩,.empty f⟩
    obtain ⟨i,u⟩ := w.rack.packed.tip f
    have c := billed w y₁ u
    have z := peek_size w y₁ u
    have z' := peek_ink w y₁ u
    by_cases b : barrier v rate t a.c p₀ q₀
    · have s := spent_pop w.rack u
      have y : touched a.c ≤ mass a.c := (Nat.le_add_left _ _).trans (s.trans (spent_le (pop a.c)))
      exact ⟨a,0,0,⟨.idle w,p,.inr b⟩,.stuck f b y (z.le.trans c.large.le)⟩

    have m : toll rate (p₀+(a.e i).area.card) (q₀+(rich h χ (a.e i).area).card) ≤ t := by
      rw [←z,←z']
      exact not_lt.mp b
    obtain ⟨a',run,y,d⟩ := next w y₁ u sound δ
    have l := d.drops.plain
    have n' : Decay.left h a'.S a'.V a'.e < n := by have := d.pos;omega
    obtain ⟨b',p₂,q₂,v₀,v₁⟩ := ih _ n' y (y₁.thin d.sub) m le_rfl
    refine ⟨b',_,_,⟨.more w d v₀.path,?_,?_⟩,Reached.grow f m d ?_ run v₁⟩
    · rw [←add_assoc p₀,←add_assoc q₀]
      exact v₀.fee
    · rw [←add_assoc p₀,←add_assoc q₀]
      exact v₀.stop
    · exact c.base.trans ((Nat.le_succ _).trans (charge c))


end NR15.Root.Stroll
