import NR15.Root.TaxState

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

variable (basis : Fare.Basis N Q₀ R g G H₁ ε)
    (settings : Phase.Settings N R g ε v H₀)
    (nc : NoCycle (remaining M o o ∅) rank o o)
    (st : Stage M W U V₀ o a c rank γ id v N Q₀ R g G H₁ L₀ ε H₀ s₀ h u₄ u cache
      p₃ q₃ thin sum bill W₀)
local notation "jKit" => Band.kit N Q₀ G H₁
local notation "lvl" => bank N Q₀ R g G H₁ ε
local notation "pay" => wage Q₀ R g G H₁ ε
local notation "rate₁" => rate Q₀ R g
local notation "χ₀" => color γ
local notation "K₀" => remaining M o a U
local notation "D₀" => chamber v s₀

include basis st
theorem Stage.fits (z : W₀ ≤ W₁) (w : Peak R g W₁) : rate₁ W₁ s₀.1.2 := by
  have q := st.volume.inside
  exact basis.fits w ⟨q.1,fun a => (q.2 a).trans z⟩
omit basis in
theorem Stage.run (W' : ℕ) :
    Running jKit (lvl W') (Cargo.panel u₄.c) (consume v s₀ u₄.c) cache :=
  Fare.vary st.running

include settings
theorem Stage.drive (z : W₀ ≤ W₁) (w : Peak R g W₁) :
    Drive.Setup K₀ h (priority I rank) (slot v id) χ₀ (namesOf Y (W \ U))
      (world rank o a (W \ U)) N (valid rank o a (W \ U) id v) D₀ u₄ u p₃ q₃
      jKit (lvl W₁) ε (pay W₁) R 5 := by
  have a := basis.setup w
  have f := st.fits basis z w
  have m : black v ≤ R := ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Nat.le_succ _)).trans settings.lim.rows
  exact ⟨st.now,prepared st.progress.cur st.scope.realm st.seed settings.room m
      (Fare.covers a basis.extra f (basis.cover w)),
    fun _ b _ s => current_permit b s _,st.clear,st.base,st.clean,st.flow,
    ⟨settings.room,st.room.space,st.room.dark⟩,Fare.context a,Fare.rates a f⟩

end NR15.Root.Board.Tax
