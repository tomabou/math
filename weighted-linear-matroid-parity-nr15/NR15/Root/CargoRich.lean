import NR15.Root.CargoJob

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

def Fork (h : I → I) (x : I) :=
  ∃ y z, h y = x ∧ h z = x ∧ y ≠ x ∧ z ≠ x ∧ y ≠ z

open scoped Classical in
def rich (h : I → I) (χ : I → Bool) (S : Finset I) :=
  S.filter (fun i => χ i = true ∨ Fork h i)

theorem in_rich : x ∈ rich h χ S ↔ x ∈ S ∧ (χ x = true ∨ Fork h x) := by
  classical
  exact mem_filter

theorem dark_rich : dark χ S ⊆ rich h χ S :=
  fun _ q => in_rich.mpr ((mem_filter.mp q).imp_right Or.inl)

theorem rich_sub (h : I → I) (χ : I → Bool) (S : Finset I) : rich h χ S ⊆ S :=
  by classical exact filter_subset ..

theorem rich_mono (p : Q ⊆ S) : rich h χ Q ⊆ rich h χ S :=
  fun _ y => in_rich.mpr ((in_rich.mp y).imp_left (fun m => p m))

theorem rich_union : rich h χ (S ∪ Q) = rich h χ S ∪ rich h χ Q := by
  classical
  exact filter_union ..

theorem rich_sdiff : rich h χ (S \ Q) = rich h χ S \ rich h χ Q := by
  ext; simp only [in_rich,mem_sdiff];tauto

theorem rich_split (q : Q ⊆ S) :
    (rich h χ Q).card + (rich h χ (S \ Q)).card = (rich h χ S).card := by
  rw [rich_sdiff,card_sdiff_of_subset (rich_mono q),Nat.add_sub_of_le (card_le_card (rich_mono q))]

theorem flag_fork (a : UnitStar h x S) (p : 2 < S.card) : Fork h x := by
  have d : 1 < (S.erase x).card := by
    have := card_erase_add_one a.mem
    omega
  obtain ⟨y,t,z,b,q⟩ := one_lt_card.mp d
  exact ⟨y,z,(a.2 _).mp (mem_erase.mp t).2,(a.2 _).mp (mem_erase.mp b).2,
    (mem_erase.mp t).1,(mem_erase.mp b).1,q⟩

theorem rich_pos (p : x ∈ S) (q : χ x = true ∨ Fork h x) :
    0 < (rich h χ S).card := card_pos.mpr ⟨_,in_rich.mpr ⟨p,q⟩⟩

theorem dark_le : (dark χ S).card ≤ (rich h χ S).card :=
  card_le_card dark_rich

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
def darkRows (B : Gate.Board) := (Gate.rows B).filter (fun i => Gate.hue B i)
def reserved (B : Gate.Board) :=
  ((Gate.cols B).filter (fun i => Gate.ink B i = true ∨ Gate.family B i ≠ i)).image
    (Gate.family B)

def charge (B : Gate.Board) := (darkRows B).card + (reserved B).card

theorem row : i ∈ darkRows B ↔ i ∈ Gate.rows B ∧ Gate.hue B i = true := mem_filter

theorem reserve : i ∈ reserved B ↔ ∃ j ∈ Gate.cols B,
    (Gate.ink B j = true ∨ Gate.family B j ≠ j) ∧ Gate.family B j = i := by
  simp only [reserved,mem_image,mem_filter,and_assoc]

end NR15.Root.Cargo
