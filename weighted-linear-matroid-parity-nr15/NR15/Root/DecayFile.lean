import NR15.Root.Decay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Decay
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo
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



variable {A₀ A₁ A₂ T Z : Finset I} {l₀ : I} {k₀ : I → I}

variable (u : File K h ρ S U R V e)
include u

theorem level_at (p : i ∈ V) (q : x ∈ (e i).area) :
    level h V e x = height h (e i).area := by
  unfold level
  apply le_antisymm (Finset.sup_le ?_)
  · exact le_sup_of_le (f:=fun j => if x ∈ (e j).area then height h (e j).area else 0)
      p (by rw [ite_eq_left q])
  intro j m
  split
  next t =>
    rw [(u.equalArea (u.sub m) (u.sub p)).resolve_left (fun d => disjoint_left.mp d t q)]
  exact Nat.zero_le _

theorem levels (p : x ∈ S) :
    ∃ i ∈ V, x ∈ (e i).area ∧ level h V e x = height h (e i).area := by
  obtain ⟨i,m,q⟩ := u.covered _ p
  exact ⟨i,m,q,level_at u m q⟩

theorem positive (p : x ∈ S) : 0 < level h V e x := by
  obtain ⟨_,_,_,d⟩ := levels u p
  rw [d];exact height_pos

theorem upper (p : A₀ ⊆ S) (s : S.card ≤ n) :
    value h V e A₀ ≤ A₀.card * (logFactor n + 2) := by
  rw [show A₀.card * (logFactor n + 2) = ∑ _i ∈ A₀, (logFactor n + 2) by simp]
  apply sum_le_sum
  intro x m
  obtain ⟨i,y,_,d⟩ := levels u (p m)
  rw [d]; exact height_le ((card_le_card (u.bounded _ y)).trans s)

end NR15.Root.Decay
