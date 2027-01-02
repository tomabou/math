import NR15.Root.ExitRun

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Exit
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}



variable {z₀ : Last.Answer} {d : Bool} {V : Finset I}
    (r : Record M W U o a rank γ id v y₀)

variable {g Q₀ Y₀ H₁ W₀ W₁ : ℕ} {C : ℝ} {J₂ : Job F (Last.Request F) Last.Answer}
    (basis : Fare.Basis N Q₀ R g G H₁ ε) (settings : Phase.Settings N R g ε v H₀)
    (service : Last.Sound J₂ ε C) (vol : Tax.Volume R g o a s₀ W₀)
    (pr : Phase.Progress M W U V o a c rank γ id v N R g ε H₀ s₀ thin sum bill)
    (units : W.card ≤ R)
    (close : s₀.1.1.1 < g → Board.Within (remaining M o a U) rank o a (W \ U) ∅)

include settings basis vol pr
theorem cover :
    Tax.charge N Q₀ R g G H₁ (capacity v) ε W₀ (g+3) (25*(N*Q₀)) sum +
      fee v s₀.1.1 s₀.1.2 ε N ≤
    Tax.charge N Q₀ R g G H₁ (capacity v) ε W₀ (g+4) (32*(N*Q₀)) sum := by
  have e := basis.setup vol.peak
  have x := Fare.covers e basis.extra (basis.fits vol.peak vol.inside) (basis.cover vol.peak)
  have a := fee_paid pr.cur.toRecord settings x
  have y := le_trans (Nat.cast_le.mpr a) (Fare.extra (m:=capacity v) e settings.room)
  apply le_trans (add_le_add le_rfl y)
  unfold Tax.charge Fare.score Fare.ticket
  change _ + Fare.tally _ _ _ _ _ _ _ 1 (1+8*Haul.cost (Band.kit N Q₀ G H₁) N 0) 0 ≤ _
  rw [←Fare.tally_add]
  apply Fare.tally_mono e (by omega) _ (by omega)
  have k : Haul.cost (Band.kit N Q₀ G H₁) N 0 = 4*(N*Q₀) := by
    change 4*Q₀*N+N*0 = _
    ring
  rw [k]
  omega

end NR15.Root.Board.Exit
