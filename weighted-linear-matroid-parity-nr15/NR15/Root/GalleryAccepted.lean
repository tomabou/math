import NR15.Root.Gallery

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Gallery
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

abbrev valid (rank : ∀ i,Y i → ℕ) (o a : ∀ i,Y i) (W : Finset I)
    (id : Plain I Y → ℕ) (v : View F) := Permit rank o a W (slot v id)

abbrev Prepared (M : Matrix (Plain I Y) (Plain I Y) F) (W U : Finset I)
    (o a : ∀ i,Y i) (rank : ∀ i,Y i → ℕ) (γ : Plain I Y → Bool)
    (id : Plain I Y → ℕ) (v : View F) (s : Phase.Pair F) (h : Axis I Y → Axis I Y)
    (S : Finset (Axis I Y)) (N R : ℕ) (ε : ℝ) (X : ℕ) :=
  Cargo.Open (remaining M o a U) h (priority I rank) (slot v id) (color γ)
    (world rank o a (W \ U)) S N (valid rank o a (W \ U) id v) ε X R (chamber v s)

theorem prepared (d : Phase.Seen M W U o a rank γ id v s₀.1)
    (realm : Realm rank o a S h)
    (seed : Admissible rank o a (W \ U) id γ v s₀.1.1 s₀.1.2)
    (n : capacity v ≤ N) (p : black v ≤ R)
    (z : Cargo.Work ε X₀ R (width s₀.1.2)) :
    Prepared M W U o a rank γ id v s₀ h S N R ε X₀ := by
  exact ⟨office d realm,⟨z,d.limit.trans p⟩,seed,n,
    (card_le_card (filter_subset_filter _ (realm_world realm))).trans
      ((d.world_width d.trace).trans p)⟩

abbrev Current (M : Matrix (Plain I Y) (Plain I Y) F) (W U : Finset I)
    (o a : ∀ i,Y i) (rank : ∀ i,Y i → ℕ) (γ : Plain I Y → Bool)
    (id : Plain I Y → ℕ) (v : View F) (s : Phase.Pair F) (h : Axis I Y → Axis I Y)
    (N : ℕ) (u : Place (Axis I Y) F) :=
  Good (remaining M o a U) h (priority I rank) (slot v id) (color γ)
    (namesOf Y (W \ U)) (world rank o a (W \ U)) N (valid rank o a (W \ U) id v)
    (chamber v s) u

abbrev Accepted (M : Matrix (Plain I Y) (Plain I Y) F) (W U : Finset I)
    (o a : ∀ i,Y i) (rank : ∀ i,Y i → ℕ) (γ : Plain I Y → Bool)
    (id : Plain I Y → ℕ) (v : View F) (s : Phase.Pair F) (h : Axis I Y → Axis I Y)
    (N : ℕ) (kit : Kit) (u z u₁ : Place (Axis I Y) F) (p q p₀ q₀ : ℕ)
    (Q : Finset (Axis I Y)) (i : J) (x : Axis I Y) (P H : Finset ℕ)
    (rep : Gate.Horizon.Report F) (k m : ℕ) :=
  Win (remaining M o a U) rank o a h (W \ U) (slot v id) (color γ)
    (world rank o a (W \ U)) N (valid rank o a (W \ U) id v) (chamber v s)
    kit u z u₁ p q p₀ q₀ Q i x P H rep k m

end NR15.Root.Board.Gallery
