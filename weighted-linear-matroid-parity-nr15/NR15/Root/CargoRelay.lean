import NR15.Root.CargoCharge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X p r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable (w : FirstLine K h ρ S x f L ι χ m s wire own control)
include w
local notation "cur" => Gate.extent B
local notation "len" => Wires.len (Prod.fst wire)
local notation "I₀" => zone B (len)
local notation "count" => Display.width (len) (χ x)
local notation "lane" => zone B (count)
local notation "pins" => firstPlace (cur) t b m (ι x) (χ x) wire
local notation "output" => grow B (count) (pins)

theorem relay_charge (a : Gate.sources B ≤ (cur))
    (z₀ : Carrier.Sized χ S wire.1 n) :
    charge (output) ≤ charge B + 3*(rich h χ S).card := by
  let P := (range (len)).filter fun i => Wires.palette wire.1 i
  let G := bonus ((cur)+(len)) (χ x)
  let H := P.image (addr (cur) (len)) ∪ G
  have c : G.card ≤ (rich h χ S).card := bonus_rich (show x ∈ S from w.cert.atPin)
  have a₀ : P.card ≤ (rich h χ S).card :=
    w.feeds.indices.2.ge.trans (z₀.black.trans dark_le)
  have l : H.card ≤ (rich h χ S).card + (rich h χ S).card :=
    (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans a₀) c)
  refine (grow_charge (G:=G) (H:=H) a ?_ ?_).trans (Nat.add_le_add_left (by omega) _)
  · intro i p g
    rcases w.split p with y|⟨d,rfl⟩
    · rw [Gate.hue,w.place y] at g
      contradiction
    simp [G,bonus,d]
  intro i p q
  rw [w.family p] at q ⊢
  rcases w.split p with y|⟨d,rfl⟩
  · have k := q.resolve_right (not_not.mpr rfl)
    rw [Gate.ink,w.place y] at k
    exact mem_union_left _ (mem_image.mpr
      ⟨_,mem_filter.mpr ⟨mem_range.mpr (slot_lt y),k⟩,addr_index y⟩)
  exact mem_union_right _ (by simp [G,bonus,d])

end NR15.Root.Cargo
