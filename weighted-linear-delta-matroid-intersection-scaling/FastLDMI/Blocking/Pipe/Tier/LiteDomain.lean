import FastLDMI.Blocking.Pipe.Tier.LiteOperations

/-! Static geometry for packed columns. Every stage sees the same source set and an initial segment of the ordinary bands. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] {T₀ : Finset I}
variable {width depth : ℕ}

structure Domain (I : Type) where
  sources : Finset I
  ordinary : Finset I
  width : ℕ
  levels : ℕ

namespace Domain
variable {s : Domain I}

def tile (s : Domain I) (n : ℕ) :=
  Bank.slab I s.width n ∩ s.ordinary

def remaining (s : Domain I) (n : ℕ) :=
  s.sources ∪ (Bank.lower I (s.width*n) ∩ s.ordinary)

def live (s : Domain I) := s.sources ∪ s.ordinary

structure Valid (s : Domain I) : Prop where
  separate : Disjoint s.sources s.ordinary
  positive : 0 < s.width
  enough : Fintype.card I ≤ s.width*s.levels

theorem small (s : Domain I) (n : ℕ) : (s.tile n).card ≤ s.width :=
  (card_le_card inter_subset_left).trans Bank.slab_size

theorem tile_band (p : i ∈ s.tile n) : bandOf s.width i = n :=
  band_in (mem_inter.mp p).1

theorem inside (h : s.Valid) (i : I) : bandOf s.width i < s.levels := by
  rw [bandOf,Nat.div_lt_iff_lt_mul h.positive,mul_comm]
  exact (Bank.rank i).isLt.trans_le h.enough

theorem tile_of (h : s.Valid) (v : i ∈ s.ordinary) :
    i ∈ s.tile (bandOf s.width i) :=
  mem_inter.mpr ⟨band_back h.positive _,v⟩

theorem mem_remaining (h : s.Valid) :
    i ∈ s.remaining n ↔ i ∈ s.sources ∨ bandOf s.width i < n ∧ i ∈ s.ordinary := by
  rw [remaining,mem_union,mem_inter,Bank.in_lower,bandOf,
    Nat.div_lt_iff_lt_mul h.positive,mul_comm n]

theorem before (h : s.Valid) : s.remaining s.levels = s.live := by
  ext i
  rw [mem_remaining h,live,mem_union,and_iff_right (inside h _)]

theorem after (h : s.Valid) (n : ℕ) :
    s.remaining (n+1) \ s.tile n = s.remaining n := by
  ext i
  have t : i ∈ s.tile n ↔ bandOf s.width i = n ∧ i ∈ s.ordinary :=
    ⟨fun w => ⟨tile_band w,(mem_inter.mp w).2⟩,
      fun w => w.1 ▸ tile_of h w.2⟩
  rw [mem_sdiff,mem_remaining h,t,mem_remaining h]
  have : i ∈ s.sources → i ∈ s.ordinary → False := fun m => disjoint_left.mp h.separate m
  grind

theorem slabs (s : Domain I) (n : ℕ) :
    Bank.rows s.ordinary s.width (n+1) =
      s.tile n::Bank.rows s.ordinary s.width n := rfl

end Domain

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

