import FastLDMI.Blocking.Pipe.Tier.LitePresence

/-! A precomputed list and within-page offsets accompany each slab mask. Every page can be scanned without testing inactive row addresses. -/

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

variable {s : Domain I}

def entries (o : Arms.Dag.Order I) (H : Finset I) :=
  o.axis.indices.filter (fun i => decide (i ∈ H))

theorem entries_mem : i ∈ entries o H ↔ i ∈ H := by
  have n : i ∈ o.axis.indices := List.mem_toFinset.mp (by simp [Axis.complete])
  simp [entries,n]

@[simp] theorem entries_set (o : Arms.Dag.Order I) (H : Finset I) :
    (entries o H).toFinset = H := by ext i;simp only [List.mem_toFinset,entries_mem]

@[simp] theorem entries_length (o : Arms.Dag.Order I) (H : Finset I) :
    (entries o H).length = H.card := by
  have h : (entries o H).Nodup := o.axis.nodup.filter _
  exact (List.toFinset_card_of_nodup h).symm.trans (congrArg Finset.card (entries_set o _))

def address (i : I) (width : ℕ) := (Bank.rank i).val % width

theorem same_entry (a : i ∈ s.tile n) (b : j ∈ s.tile n) (h : address i s.width = address j s.width) :
    i = j := by
  have y := (Domain.tile_band a).trans (Domain.tile_band b).symm
  unfold bandOf at y
  unfold address at h
  apply Bank.rank_strict.injective
  apply Fin.ext
  conv_lhs => rw [←Nat.mod_add_div (Bank.rank i).val s.width, y,h]
  rw [Nat.mod_add_div]

theorem entry_bound (h : 0 < width) (i : I) : address i width < width :=
  Nat.mod_lt _ h

/-- Preprocessing one list: scan a mask, form cells, then write the
address table for these cells. The two small integer operations are
quotient and remainder on the finite rank. -/
def enumerate (o : Arms.Dag.Order I) (H : Finset I) : Result (List I) :=
  ⟨entries o H,callWith 2+produce 1+o.axis.len*(test1+fetch1+fetch1+test1+produce 2+
    2*arith1+2*store1+pass1)⟩

theorem enumerate_cost (o : Arms.Dag.Order I) (H : Finset I) :
    (enumerate o H).cost ≤ 24*(o.axis.len+1) := by simp only [enumerate];scalar_charges

theorem light_use (o : Arms.Dag.Order I) (H : Finset I) (x : I → K) :
    (light (entries o H) x).value = lit H x ∧
      (light (entries o H) x).cost ≤ 16*(H.card+1) := by
  rw [light_ok,entries_set]
  exact ⟨rfl,by simpa using light_bound (entries o H) x⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

