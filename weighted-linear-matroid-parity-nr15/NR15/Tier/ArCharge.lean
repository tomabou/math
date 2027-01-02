import NR15.Tier.ArEdges
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
local notation "fin" => Runs.tip D
local notation "stamp" => level n κ
local notation "markedAt" => Reel.flagged κ μ
local notation "wt" => lengthAt (Γ)
local notation "costOf" => beginAt (Γ)
local notation "price0" => localAt (Γ) P

variable {L : Layers}
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


variable {C C' : ℕ → Option ℤ}

def cell (L : Layers) (k : ℕ) := Ico (start L k) (stop L k+1)

def across (n : ℕ) (κ : Replace.Packet F) (L : Layers)
    (C : ℕ → Option ℤ) (j : ℕ) :=
  if b : ∃ k < L.1, j ∈ cell L k then
    Height.lower (C b.choose)
      (beginAt (orderTag n κ) j - beginAt (orderTag n κ) (start L b.choose))
  else none

structure Extends (n : ℕ) (κ : Replace.Packet F) (L : Layers)
    (C C' : ℕ → Option ℤ) : Prop where
  inside : ∀ k < L.1, ∀ t ∈ cell L k,
    C' t = Height.lower (C k) (beginAt (orderTag n κ) t - beginAt (orderTag n κ) (start L k))
  outside : ∀ t, C' t ≠ none → ∃ k < L.1, t ∈ cell L k

theorem in_cell : t ∈ cell L k ↔ lo₀ k ≤ t ∧ t ≤ hi₀ k := by
  rw [cell,mem_Ico,Nat.lt_succ_iff]

theorem meet_merge (z : Option ℤ) (a b c : ℤ) :
    meet z a (b+c-a) ≤ meet z a (b-a) + meet (Height.lower z (b-a)) b c := by
  cases z
  · simp [meet,Height.lower]
  simp only [Height.lower,Option.map,meet]
  split_ifs <;> omega

namespace Layered
variable (z₀ : Layered κ D μ q L) (h : Given n d N H Q κ D p₀ μ m)
include z₀ h

theorem separate : Set.PairwiseDisjoint (↑(range L.1)) (cell L) := by
  intro k w l d r
  apply disjoint_left.mpr
  intro t b a
  obtain ⟨p,e⟩ := in_cell.mp a
  obtain ⟨u,v⟩ := in_cell.mp b
  rcases lt_or_gt_of_ne r with f|f
  · exact (z₀.ordered h f (mem_range.mp d)).not_ge (p.trans v)
  exact (z₀.ordered h f (mem_range.mp w)).not_ge (u.trans e)

theorem lifted (C : ℕ → Option ℤ) : Extends n κ L C (across n κ L C) := by
  constructor
  · intro k w t a
    let b : ∃ k < L.1, t ∈ cell L k := ⟨k,w,a⟩
    have d : b.choose = k := by
      by_contra u
      exact disjoint_left.mp (z₀.separate h (mem_range.mpr b.choose_spec.1)
        (mem_range.mpr w) u) b.choose_spec.2 a
    rw [across,dite_eq_left b,d]
  intro t w
  exact Classical.byContradiction fun b => w (dite_eq_right b)

variable (x₀ : Extends n κ L C C')
include x₀

theorem inner (u : k < L.1) (v : lo₀ k ≤ t) (r : t < hi₀ k) : linked (Γ) C' t := by
  right
  refine ⟨_,z₀.advance h u v r,?_⟩
  rw [x₀.inside k u t (in_cell.mpr ⟨v,r.le⟩),
    x₀.inside k u (t+1) (in_cell.mpr ⟨v.trans (Nat.le_succ _),r⟩),z₀.fee_step h u v r]
  cases C k <;> simp [Height.lower]; ring

theorem boundary_link (u : k < L.1) (r : linked (Λ) C k) : linked (Γ) C' (hi₀ k) := by
  have f := x₀.inside k u _ (in_cell.mpr ⟨z₀.nonempty k u,le_rfl⟩)
  rcases r with g|⟨l,e,q⟩
  · left
    rw [f,g];rfl
  have b : l < L.1 := by obtain ⟨_,_,_,v,_⟩ := e;exact v
  refine .inr ⟨_,z₀.raw_link h e,?_⟩
  rw [span u] at q
  rw [f,x₀.inside l b _ (in_cell.mpr ⟨le_rfl,z₀.nonempty _ b⟩),← q]
  cases C k <;> simp [Height.lower]; ring

theorem paid_until (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k) :
    meet (C k) (costOf (lo₀ k)) (costOf t + wt t - costOf (lo₀ k)) ≤
      (∑ j ∈ Ico (lo₀ k) t, Height.tally (Γ) C' j) + meet (C' t) (costOf t) (wt t) := by
  induction t,a using Nat.le_induction with
  | base =>
    rw [x₀.inside k w _ (in_cell.mpr ⟨le_rfl,b⟩)]
    cases C k <;> simp [Height.lower]
  | succ t v ih =>
    have p := ih (Nat.le_of_succ_le b)
    rw [← sum_Ico_consecutive _ v (Nat.le_succ _),Nat.Ico_succ_singleton,sum_singleton,
      Height.tally,ite_eq_left (z₀.inner h x₀ w v b),sub_zero]
    rw [x₀.inside k w _ (in_cell.mpr ⟨v.trans (Nat.le_succ _),b⟩)]
    refine (meet_merge _ _ _ _).trans (add_le_add ?_ le_rfl)
    rw [z₀.fee_step h w v b]
    exact p

theorem paid_cell (w : k < L.1) : Height.tally (Λ) C k ≤ ∑ j ∈ cell L k, Height.tally (Γ) C' j := by
  have a := z₀.nonempty _ w
  have p := z₀.paid_until h x₀ w a le_rfl
  rw [cell,← sum_Ico_consecutive _ a (Nat.le_succ _),Nat.Ico_succ_singleton,sum_singleton,
    Height.tally,Height.tally,span w,start_fee w]
  split
  next r =>
    rw [ite_eq_left (z₀.boundary_link h x₀ w r)]
    omega
  split <;> omega

end Layered
end NR15.Hull

