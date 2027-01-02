import NR15.Root.Guide

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}

variable (store₀ : Stored K owner e χ v₁) (token : ∀ i, f₁ (e i) = f i)
  (rd : Reading pre a b w.wire w.pegs w.vec e χ)
  (s : Framed w) (s₁ : Stars K owner) (p₀ : Painted w K f χ price b)

variable {z₀ : Strip} {y : Vista} (st : StripAt w z₀) (vs : VistaAt w K f y)
    (g₀ : Gauged w K f Δ)

variable {lo hi : ℕ}

variable {r₁ d₁ : ℕ}
local notation "grid₀" => picture z₀ lo hi r₁ d₁
local notation "lz" => len z₀
local notation "slice₀" => min (lo+1) (len z₀)
local notation "packed" => chosen z₀ (len z₀)

variable (guide : Guide w z₀ lo hi r₁ d₁)
include st guide

theorem Guide.bill : Index.billRows (intervals grid₀) r₁ ≤ w.width + r₁ := by
  let J := fun j => Ico j (edge z₀ j)
  let S := signs z₀ lz
  have sep : (S : Set ℕ).PairwiseDisjoint J := by
    intro i a j b e
    exact disjoint_left.mpr fun k u v => e
      ((guide.unique _ a k u).symm.trans (guide.unique _ b k v))
  have u : S.biUnion J ⊆ Finset.range w.width := by
    intro j b
    obtain ⟨i,t,h⟩ := mem_biUnion.mp b
    exact mem_range.mpr ((mem_Ico.mp h).2.trans_le (guide.represent st t).2.2)
  have a := card_le_card u
  rw [card_biUnion sep,card_range] at a
  have x := signs_ok z₀ lz
  unfold Index.billRows
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_range]
  refine Nat.add_le_add_right (le_trans ?_ a) _
  change _ ≤ ∑ j ∈ signs z₀ lz, #(J j)
  rw [← x.1,RangeCheck.support,sum_image x.inj]
  have d := x.2.le.trans guide.all
  refine le_of_eq (Eq.trans (sum_subset (s₁:=Finset.range (packed).1) (s₂:=Finset.range r₁)
      (range_mono d) ?_).symm ?_)
  swap
  · refine sum_congr rfl fun i m => ?_
    have p := mem_range.mp m
    change (tab (0,0) r₁ (spanPair z₀ packed) i).2 = #(J ((packed).2 i))
    rw [tab_in _ _ (p.trans_le d),spanPair,ite_eq_left p,show J = fun j => Ico j (edge z₀ j) from rfl,Nat.card_Ico]
  intro i m b
  change (tab (0,0) r₁ (spanPair z₀ packed) i).2 = _
  rw [tab_in _ _ (mem_range.mp m),spanPair,ite_eq_right (mt mem_range.mpr b)]

end NR15.Root.Roll
