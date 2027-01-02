import NR15.Roll.Across

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Shell

open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {x : Wave F} {V₀ : Mem (Pile F)} {Z₀ : List (Fin x.width)} {b₀ : Mem Bool}

open NR15.Root.Needles
variable {L : Hull.Layers} {M : ℕ}
local notation "χ₀" => Bands.colors n b₀
local notation "low₀" => Slice.heavy n κ b₀ (sort N H a)
local notation "high₀" => Slice.heavy n κ b₀ (sort N H b)
local notation "mid₀" => fun k => low₀ k ∧ ¬ high₀ k
local notation "zone" => Old.area n κ
local notation "sizeAt" => fun t => Finset.card (Bands.rows (χ₀) (zone t))
local notation "tip₀" => Hull.stop L
local notation "index₀" => Hull.block L

variable {V₁ : Grid F}
local notation "lit₀" => tags (scaleAt n κ b₀ D (sort N H a))
local notation "lit₁" => tags (scaleAt n κ b₀ D (sort N H b))
local notation "dusk" => overOnly (Prod.fst κ) (lit₀) (lit₁)

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ h₀ M₀ : ι → ℕ} {l₀ m₀ : ι → Mem Bool}


open NR15.Root.Carve
variable {q₁ : ℕ} {q₀ : ι → ℕ}


variable (g : Raw n (Bands.colors n b₀) κ D p₀)
include g

theorem bottom_window (q : Windowed (χ₀) κ D) (e : Partition D (fun k => ¬low₀ k) L) (p : 0 < N)
    (i : Fin n) :
    (Perch.stack (Hull.compact n κ L p₀) i).card ≤ 4*a+24 := by
  let T := Perch.stack (Hull.compact n κ L p₀) i
  change T.card ≤ _
  by_cases ht : T.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ht]
  have source (k) (v : k ∈ T) : k < L.1 := (Perch.in_stack.mp v).1
  have inside (k) (v : k ∈ T) : i ∈ zone (tip₀ k) := by
    have a := (Perch.in_stack.mp v).2
    rw [Hull.mask (source _ v)] at a
    exact a
  let l := T.min' ht
  let r := T.max' ht
  have x : l ∈ T := T.min'_mem ht
  have y : r ∈ T := T.max'_mem ht
  have f : l ≤ r := T.min'_le _ y
  have d (k l : ℕ) (h : k ≤ l) (u : l < L.1) : tip₀ k ≤ tip₀ l := by
    rcases h.eq_or_lt with rfl|a
    · exact le_rfl
    exact (e.ordered g a u).le.trans (e.nonempty _ u)
  let m := 0
  let w := a
  have gap : (sizeAt) (tip₀ r) ≤ w := by
    have low := (e.last (source _ y)).2.2
    by_contra! h
    have hp : 0 < (sizeAt) (tip₀ r) := Nat.zero_lt_of_lt h
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
    apply low
    refine ⟨?_,j,Bands.in_rows.mp hj⟩
    change N*a < Cut.mass (sort N H a) (Bands.colors n b₀) (Old.area n κ (Hull.stop L r))
    rw [dark_mass]
    change N*a < _
    rw [mul_comm N a]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h p) (Nat.le_add_right ..)
  let C := (range D.1).filter fun t =>
    m ≤ (sizeAt) (Runs.tip D t) ∧ (sizeAt) (Runs.tip D t) ≤ w ∧ i ∈ zone (Runs.tip D t)
  have h : #(T.erase r) ≤ C.card := by
    apply card_le_card_of_injOn (index₀)
    · intro k u
      obtain ⟨v,z⟩ := mem_erase.mp u
      have b₁ := source _ z
      have b₂ := e.source k b₁
      obtain ⟨s,t,_⟩ := e.last b₁
      have j := Nat.le_sub_one_of_lt t
      have z' : i ∈ zone (Runs.tip D (index₀ k)) :=
        g.inclusion b₂ s j (g.blocks.next b₂).le (inside _ z)
      have l₀ := d _ _ (show l ≤ k from T.min'_le _ z) b₁
      have r₀ : k < r := lt_of_le_of_ne (T.le_max' _ z) v
      have r₁ := (g.blocks.ordered (e.strict _ _ r₀ (source _ y))
        (e.source r (source _ y))).trans_le (e.last (source _ y)).1
      exact mem_filter.mpr ⟨mem_range.mpr b₂,
        Nat.zero_le _,
        (grows g r₁.le (e.bound g (source _ y)) z' (inside _ y)).trans gap,z'⟩
    intro k v j w f
    have z := source _ (mem_erase.mp v).2
    have y := source _ (mem_erase.mp w).2
    rcases lt_trichotomy k j with r|r|r
    · exact ((e.strict _ _ r y).ne f).elim
    · exact r
    exact ((e.strict _ _ r z).ne f.symm).elim
  have h₁ : C.card ≤ 4*(w-m)+23 := q i m w
  have h₂ := card_erase_add_one y
  unfold w at h₁
  omega


omit g
def lowPacket (n N H a : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b₀ : Mem Bool) :=
  compressed n κ D p₀ (Raw.complement κ.1 (tags (scaleAt n κ b₀ D (sort N H a))))

local notation "short₁" => lowPacket n N H a κ D p₀ b₀
variable (y : Permit n N H a b M κ D p₀ b₀)
include y

theorem Permit.low_stage (h : 4*a+14 ≤ H) :
    Match.Stage n N H H b₀ (short₁) := by
  have v := (y.raw.picked_low (y₀:=sort N H a) (b₀:=b₀)).partition
  refine ⟨v.straight y.raw,y.rank,v.le.trans y.runs,y.cols,v.le.trans (y.runs.trans y.room),
    y.highPos,le_rfl,?_⟩
  intro i
  have lim : 4*a+24 ≤ H*H := by nlinarith
  exact (bottom_window y.raw y.seen v y.pos i).trans lim

theorem Permit.low_depth (i : Fin n) :
    (Perch.stack (short₁) i).card ≤ 4*a+24 :=
  bottom_window y.raw y.seen (y.raw.picked_low (y₀:=sort N H a) (b₀:=b₀)).partition y.pos i

theorem Permit.low_eq :
    passing n κ b₀ N H a = Spur.series (Reel.step n (short₁)) (short₁).1 :=
  (y.raw.picked_low (y₀:=sort N H a) (b₀:=b₀)).partition.compressed y.raw


end NR15.Root.Shell
