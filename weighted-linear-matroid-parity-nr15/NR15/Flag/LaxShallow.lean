import NR15.Flag.LaxWide

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}


namespace Matching

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {c : ℕ → Option ℤ} {W : ℕ}
local notation "A₁" => orderTag n κ
local notation "A₂" => orderTag n η

open NR15.Cedar NR15.Laurel NR53.Branched.Refill
variable {fees : Mem ℤ} {δ : Bool}


open NR15.Filtered NR15.Root.Slice NR15.Root.Needles
open Spin.Deferred.Nested Spin.Deferred.Nested.Cut
variable {m : Menu n} {J K : Matrix (Fin n) (Fin n) F} {A : (Fin n → F) →ₗ[F] (Fin n → F)}
    {N H a : ℕ} {lit : Mem Bool}
    {x : Tableau F} {ρ ψ : Fin n → Fin n}



open NR15.Flag.Lax

private theorem align_decision (p : ℕ → Prop) (d e : DecidablePred p) (n : ℕ) :
    @Finset.filter _ p d (range n) = @Finset.filter _ p e (range n) := by
  rw [Subsingleton.elim d e]

def shallow (κ : Replace.Packet F) (lit : Mem Bool) (N H a : ℕ) (i : Fin n) :=
  ((range κ.1).filter (fun k => ¬heavy n κ lit (Slice.sort N H a) k ∧ i ∈ Old.area n κ k)).card

local notation "pick" => fun k => ¬heavy n κ lit (Slice.sort N H a) k
local notation "pick₁" => fun k => ¬heavy n η lit (Slice.sort N H a) k
local notation "bound₀" => shallow κ lit N H a

theorem shallow_cover (c : Match.Straight n χ κ) (h : k < κ.1)
    (x : i ∈ Old.area n κ k) (p : pick k) : mountSlot κ i k ≤ bound₀ i := by
  rw [mountSlot,show Glass.depth κ i.val k + 1 = Glass.depth κ i.val (k+1) from
    by rw [Glass.depth_succ,ite_eq_left (show Glass.has κ i.val k = true from x)]]
  apply card_le_card
  intro t z
  obtain ⟨u,y⟩ := mem_filter.mp z
  have v : i ∈ Old.area n κ t := y
  have m := Nat.le_of_lt_succ (mem_range.mp u)
  have q : pick t := by
    rcases m.eq_or_lt with rfl|r
    · exact p
    have sub := (c.ordered.monotone _ _ r h).resolve_right
      (fun j => Set.disjoint_left.mp j x v)
    exact down t (r.trans h) k h sub p
  exact mem_filter.mpr ⟨mem_range.mpr (m.trans_lt h),q,v⟩

theorem shallow_under (c : Match.Straight n χ κ) (h : k < κ.1)
    (x : i ∈ Old.area n κ k) (p : mountSlot κ i k ≤ bound₀ i) : pick k := by
  intro e
  have m : bound₀ i ≤ Glass.depth κ i.val k := by
    apply card_le_card
    intro t z
    obtain ⟨u,y,v⟩ := mem_filter.mp z
    refine mem_filter.mpr ⟨mem_range.mpr ?_,v⟩
    have b := mem_range.mp u
    rcases lt_trichotomy t k with r|r|r
    · exact r
    · subst t; exact (y e).elim
    have sub := (c.ordered.monotone _ _ r b).resolve_right
      (fun j => Set.disjoint_left.mp j v x)
    exact (down k h t b sub y e).elim
  exact (Nat.lt_irrefl _) (p.trans m)

theorem shallow_depth (c : Charted n κ χ z) (i : Fin n) : bound₀ i ≤ depthOf z i := by
  rw [depthOf,(c.slots i).size]
  exact card_le_card fun t b => mem_filter.mpr
    ⟨(mem_filter.mp b).1,(mem_filter.mp b).2.2⟩

theorem shallow_fold (s : Trace n η κ') (w : Wide n η)
    (i : Fin n) : shallow κ' lit N H a i ≤ shallow η lit N H a i := by
  obtain ⟨_,p,t⟩ := folded s w
  have eq (φ : Replace.Packet F) : shallow φ lit N H a i =
      (NR15.Flag.Lax.picked φ (fun L (_ : Fin n) => ¬big (Slice.sort N H a) (fun j => lit j.val) L ∧ i ∈ L)).card := by
    unfold shallow NR15.Flag.Lax.picked
    congr 1
    exact align_decision _ _ _ _
  rw [eq,eq]
  exact score_le p t _

end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil

