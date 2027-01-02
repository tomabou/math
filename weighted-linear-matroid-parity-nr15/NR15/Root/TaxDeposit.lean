import NR15.Root.TaxPending

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Tax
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


open Fare
variable {g Q₀ Y₀ H₁ W₀ W₁ : ℕ} {U₁ : Finset I} {c₁ : ∀ i, Y i}

variable {s₁ : Phase.Pair F} {thin₁ sum₁ bill₁ : ℕ}
    {p₃ q₃ p₄ q₄ L₀ : ℕ} {u₄ u₅ u₆ : Place (Axis I Y) F}
    {J₁ : Job F (TF.Request F) (Loom.Package F)}
open Gallery

open Haul (cost)
def deposit (kit : Kit) (h : Axis I Y → Axis I Y) (χ : Axis I Y → Bool)
    (u : Place (Axis I Y) F) (p q : ℕ) : ℕ :=
  cost kit p q + 2*cost kit (Decay.left h u.S u.V u.e) (Decay.right h χ u.S u.V u.e)

lemma cost_add (kit : Kit) (p q x y : ℕ) :
    cost kit (p+x) (q+y) = cost kit p q + cost kit x y :=
  toll_add _ .. 

theorem pay_lose (kit : Kit) (p₃ q₃ : ℕ)
    (f : Motion h χ X₀ u u₁ p₀ q₀) :
    cost kit (p₃+p₀) (q₃+q₀) ≤ deposit kit h χ u p₃ q₃ := by
  have t := Haul.cost_step kit f.drops.plain f.drops.ink
  rw [cost_add] at t
  rw [cost_add,deposit]
  omega
theorem pay_win (p₃ q₃ : ℕ)
    (f : Motion h χ X₀ u u₂ p₁ q₁)
    (z : cost kit p₀ q₀ ≤ 1 + 2*cost kit p₁ q₁)
    (d : Tend.Delivered h p χ u₂.S u₂.V u₂.e X₀ u₅ u₆ p₄ q₄) :
    cost kit (p₃+p₀) (q₃+q₀) + cost kit p₄ q₄ + deposit kit p χ u₆ p₄ q₄ ≤
      1 + deposit kit h χ u p₃ q₃ := by
  have t := Haul.cost_step kit f.drops.plain f.drops.ink
  have y := Haul.cost_step kit d.drops.plain d.drops.ink
  rw [cost_add] at t y
  rw [cost_add,deposit,deposit]
  omega

theorem retag (w : Fare.Basis N Q₀ R g G H₁ ε) (p : Peak R g W₁)
    (f : rate Q₀ R g W₁ D₀) (D : Port.Factors F) (u : Port.width D = Port.width D₀) :
    Gate.Track.Tariff (Band.kit N Q₀ G H₁) (bank N Q₀ R g G H₁ ε W₁) D 5 ε :=
  Fare.tariff (w.setup p) (by unfold Band.Fits;rw [u];exact f)

end NR15.Root.Board.Tax
