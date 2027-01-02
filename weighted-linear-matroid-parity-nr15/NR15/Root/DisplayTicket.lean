import NR15.Root.DisplayForceFrom

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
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
open Vault Carrier Port
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {z₀ z₁ : Notes F} {p₀ q₀ k₀ : ℕ}

open NR15.Root.Display
variable {e : ℕ → Hall.Role (Axis I Y) F} {R V H P : Finset ℕ} {j₀ : ℕ}
  {B₀ : Gate.Board} {Y₀ : Cards F} {r : ℕ → ℕ} {τ : ℕ}

local notation "ι" => slot v id
local notation "shade" => color γ
local notation "beforeK" => remaining M o a U
local notation "points" => pair (pivot I o a i) x
local notation "afterS" => activeSet rank o b S
local notation "afterH" => activeOwner rank o b S
variable (w : Terminal (remaining M o a U) rank o a S D h (W \ U) R V e i)
include w

theorem Terminal.ground (q : H ⊆ R) :
    Ground (world rank o a (W \ U)) e H (V ∩ H) := by
  have u : S ⊆ world rank o a (W \ U) := subset_union_left.trans (realm_world w.realm)
  constructor
  · intro j d
    have p := w.file.atPin (q d)
    by_cases b : j ∈ V
    · exact u (w.file.bounded _ b p)
    exact world_units (w.file.source_area (mem_sdiff.mpr ⟨q d,b⟩) p)
  intro i d
  exact (w.file.bounded _ (mem_inter.mp d).1).trans u

omit w in
def pass (l : ℕ) (B : Gate.Board) (Y : Cards F) (s : Stack) (d : ℕ × ℕ) : Turn.Ticket F :=
  ((home l B Y,s),Gate.extent B,d)

theorem Terminal.issued (pre : Record M W U o a rank γ id v y₀)
    (q : H ⊆ R) (c : P ⊆ H)
    (panel : Panel ι shade (capacity v) z₀ e H (V ∩ H) r B₀)
    (label : Labels ι shade (capacity v) e H r B₀ Y₀)
    (g : Gate.Entries (Pipe.plus r P) s) :
    Turn.Issued rank id v o a (W \ U) e H P i x r
      (pass (capacity v) B₀ Y₀ s (ι (pivot I o a i),ι x)) := by
  have u := w.ground q
  have t : Ground (stock rank o a (W \ U)) e H (V ∩ H) :=
    ⟨fun j d => world_sub (u.out j d),fun j d => (u.input j d).trans world_sub⟩
  refine ⟨c,g,label.mask panel,label.faces panel t ?_,?_,rfl⟩
  · exact fun _ d => pre.scope _ (pre.stock a U d)
  intro j d
  exact label.patch panel (c d)

end NR15.Root.Board
