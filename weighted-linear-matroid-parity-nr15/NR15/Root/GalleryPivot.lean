import NR15.Root.GalleryPack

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

variable {thin sum bill : ℕ}

variable (w : Accepted M W U o a rank γ id v s₀ h N kit u u₂ u₁ p₁ q₁ p₀ q₀ Q i x P H rep k₀ m)
include w

variable (d : Delivered (remaining M o a U) rank o a u₂.S (W \ U) u₂.V u₂.e i x P b Z)
    (pre : Phase.Seen M W U o a rank γ id v s₀.1)
    (nc : NoCycle (remaining M o o ∅) rank o o)
include d pre
local notation "kT" => assign ((v,u₁.c),u₁.d,rep)
local notation "tT" => Turn.ticket R G v s₀ kT
local notation "yT" => Turn.newValue v s₀ kT
local notation "B₀" => keepAt u₁ (Prod.snd (Prod.fst (Prod.snd rep)))
local notation "beforeK" => remaining M o a U
local notation "afterK" => remaining M o b (U ∪ Z)
local notation "toS" => activeSet rank o b u₂.S
local notation "toH" => activeOwner rank o b u₂.S
local notation "toW" => (toS ∪ namesOf Y ((W \ U) \ Z))
local notation "points" => pair (pivot I o a i) x
local notation "ι" => slot v id
local notation "shade" => color γ

variable (start : Haul.Initial (remaining M o a U) h (priority I rank) (slot v id) (color γ)
    (namesOf Y (W \ U)) (world rank o a (W \ U)) N (valid rank o a (W \ U) id v)
    (chamber v s₀) u kit level ε X₀ R k₁)

theorem logical : P.card ≤ (changes a b).card*2+2 := by
  rw [←(issued w pre.toRecord).list.2]
  exact Turn.raw_width w.hit.claim d pre (issued w pre.toRecord)

theorem logical_small : (changes a b).card*2+2 ≤ 2*black v := by
  rw [←Turn.physical_size w.hit.claim d pre (issued w pre.toRecord)]
  exact gap_width pre.toRecord (updated w d pre) subset_union_left d.rise

theorem actual : (Pipe.plus u₂.g P).card ≤ 4*((changes a b).card+1) := by
  exact (card_union_le _ _).trans <| by
    have q : (P.image u₂.g).card ≤ P.card := card_image_le
    have y := logical w d pre
    omega

theorem actual_small : (Pipe.plus u₂.g P).card ≤ 4*black v := by
  have k := logical_small w d pre
  have l := actual w d pre
  omega

omit d pre in
theorem extent : (kT).2.1 = Cargo.mass u₁.c := by
  change Gate.extent (Gate.Horizon.current (Cargo.panel u₁.c) rep) = _
  rw [w.current]
  rfl

omit d pre in
theorem expense (h₀ : Gate.tall (plan kit) ≤ N)
    (t₀ : Haul.Size (plan kit) u₁.c u₁.d) :
    (kT).2.1 ≤ N := by
  rw [extent w]
  exact le_trans ((Nat.le_add_right _ _).trans t₀.sum) h₀

end NR15.Root.Board.Gallery
