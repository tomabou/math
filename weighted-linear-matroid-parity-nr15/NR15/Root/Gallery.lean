import NR15.Root.HaulPanel
import NR15.Root.TurnRefill
import NR15.Root.DisplayForceFrom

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

def chamber (v : View F) (s : Phase.Pair F) : Cargo.Desk F :=
  Cargo.desk s.1.2 (lot v s.1.1) (capacity v) (pigment v) (mapTo v s.1.1) (priorityAt v)
def consume (v : View F) (s : Phase.Pair F) (c : Cargo.Canvas F) :=
  Haul.ink (chamber v s) c

variable (r₀ : Record M W U o a rank γ id v y₀)
include r₀
theorem room : (world rank o a (W \ U)).card < capacity v := by
  let T := world rank o a (W \ U)
  have q : T.image (slot v id) ⊆ range (2*total v) := by
    intro j t
    obtain ⟨x,m,rfl⟩ := mem_image.mp t
    exact mem_range.mpr (r₀.real (r₀.stock a U (world_sub m))).1
  have t := card_le_card q
  rw [card_image_iff.mpr r₀.active.1,card_range] at t
  exact Nat.lt_succ_of_le t

omit r₀
variable (y₂ : Phase.Seen M W U o a rank γ id v s₀.1)
    (realm : Realm rank o a S h)
include y₂ realm

theorem office :
    Cargo.Office (remaining M o a U) h (priority I rank) (slot v id) (color γ)
      (world rank o a (W \ U)) S (chamber v s₀) :=
  ⟨Vault.Visible.sub y₂.display world_sub,y₂.graded,y₂.active.1,
    fun _ w => y₂.pigment _ (y₂.stock a U (world_sub w)),
    y₂.named y₂.current realm,
    fun _ w => y₂.priorityAt (y₂.stock a U (world_sub (realm_world realm w))),
    fun _ w => y₂.scope _ (y₂.stock a U (world_sub w)),room y₂.toRecord⟩

end NR15.Root.Board.Gallery
