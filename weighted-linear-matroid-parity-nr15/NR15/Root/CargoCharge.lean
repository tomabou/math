import NR15.Root.CargoRich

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

local notation "newB" => grow B n places

theorem grow_charge (p : Gate.sources B ≤ Gate.extent B)
    (a : ∀ i ∈ zone B n, Gate.hue (newB) i = true → i ∈ G)
    (b : ∀ i ∈ zone B n, Gate.ink (newB) i = true ∨ Gate.family (newB) i ≠ i →
      Gate.family (newB) i ∈ H) :
    charge (newB) ≤ charge B + (G.card+H.card) := by
  have x : darkRows (newB) ⊆ darkRows B ∪ G := by
    intro i d
    obtain ⟨d,h⟩ := row.mp d
    rw [rows_grow,mem_union] at d
    rcases d with t|t
    · rw [Gate.hue,grow_old t] at h
      exact mem_union_left _ (row.mpr ⟨t,h⟩)
    exact mem_union_right _ (a i t h)
  have y : reserved (newB) ⊆ reserved B ∪ H := by
    intro i d
    obtain ⟨j,k,v,rfl⟩ := reserve.mp d
    rw [cols_grow p,mem_union] at k
    rcases k with t|t
    · rw [Gate.ink,Gate.family,grow_old (Gate.sub _ t)] at v
      rw [Gate.family,grow_old (Gate.sub _ t)]
      exact mem_union_left _ (reserve.mpr ⟨_,t,v,rfl⟩)
    exact mem_union_right _ (b _ t v)
  rw [charge,charge,add_add_add_comm]
  exact Nat.add_le_add ((card_le_card x).trans (card_union_le ..))
    ((card_le_card y).trans (card_union_le ..))

def bonus (x : ℕ) (c : Bool) : Finset ℕ := if c then {x} else ∅

theorem bonus_rich (p : x ∈ S) :
    (bonus i (χ x)).card ≤ (rich h χ S).card := by
  unfold bonus
  split
  next z => rw [card_singleton]; exact rich_pos p (.inl z)
  simp

theorem charge_retire : charge (retire B s t) = charge B := by
  have h : darkRows (retire B s t) = darkRows B := by
    ext i;rw [row,row,retire_rows,Gate.hue,(retire_names (B:=B) (s:=s) (t:=t) (i:=i)).1];rfl
  have u : reserved (retire B s t) = reserved B := by
    ext i
    rw [reserve,reserve,retire_cols]
    refine exists_congr fun j => ?_
    rw [Gate.ink,(retire_names (B:=B) (s:=s) (t:=t) (i:=j)).1,
      (retire_names (B:=B) (s:=s) (t:=t) (i:=j)).2.1];rfl
  rw [charge,charge,h,u]

theorem span_charge (f : Display.Span B Y z C Y' z' t m) :
    darkRows B ⊆ darkRows C ∧ reserved B ⊆ reserved C := by
  constructor
  · intro i p
    obtain ⟨u,y⟩ := row.mp p
    exact row.mpr ⟨f.active u,(f.old_hue u).trans y⟩
  intro i p
  obtain ⟨j,k,v,rfl⟩ := reserve.mp p
  refine reserve.mpr ⟨_,f.cols k,?_,f.family _ (Gate.sub _ k)⟩
  rw [f.old_ink k,f.family _ (Gate.sub _ k)]
  exact v

end NR15.Root.Cargo
