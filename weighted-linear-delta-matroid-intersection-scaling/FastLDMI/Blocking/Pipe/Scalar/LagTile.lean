import FastLDMI.Blocking.Pipe.Scalar.Engine

/-! Band-local representations can serve every requested diagonal entry with the pending factors alone. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable (w : Zone I X K)

open Control
variable {μ : List X} {hs : List (Finset I)} {width depth cap : ℕ}
    {D : Type} {p : I → I}

def bandOf (width : ℕ) (i : I) := (Bank.rank i).val / width

theorem band_in {i : I} {j : ℕ} (h : i ∈ Bank.slab I width j) : bandOf width i = j := by
  obtain ⟨u,v⟩ := Bank.in_slab.mp h
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm];exact v
  · rw [Nat.mul_comm];exact u

theorem band_back (p : 0 < width) (i : I) : i ∈ Bank.slab I width (bandOf width i) := by
  rw [Bank.in_slab,bandOf]
  exact ⟨Nat.lt_mul_div_succ _ p,by rw [Nat.mul_comm];exact Nat.div_mul_le_self ..⟩

theorem band_size (p : 0 < width) (T : Finset I) (x : I) :
    (T.filter (fun i => bandOf width i = bandOf width x)).card ≤ width := by
  have y : T.filter (fun i => bandOf width i = bandOf width x) ⊆
      Bank.slab I width (bandOf width x) := by
    intro i h
    rw [← (mem_filter.mp h).2]
    exact band_back p i
  exact (card_le_card y).trans Bank.slab_size

theorem band_rows {i j : I} {H : Finset I} (h : H ∈ Bank.rows T width depth)
    (s : i ∈ H) (t : j ∈ H) :
    i ∈ T ∧ j ∈ T ∧ bandOf width i = bandOf width j := by
  obtain ⟨B,e,rfl⟩ := List.mem_map.mp h
  obtain ⟨u,v⟩ := mem_inter.mp s
  obtain ⟨k,l⟩ := mem_inter.mp t
  refine ⟨v,l,?_⟩
  clear h
  induction depth with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_cons.mp e with rfl|e
    · exact (band_in u).trans (band_in k).symm
    exact ih e

structure LocalData (I K : Type) where
  base : I → I → K
  terms : I → List (PairTerm I K)

def accurate (A : I → I → K) (T : Finset I) (width height : ℕ) (r : LocalData I K) :=
  (∀ x ∈ T, (r.terms x).length ≤ height) ∧
    ∀ x ∈ T, ∀ i ∈ T, bandOf width i = bandOf width x →
      r.base x i + ((r.terms x).map (fun p => p.1 i * p.2 x)).sum = A x i

variable {height : ℕ} {r : LocalData I K}

def hotTile (p : 0 < width) (v : accurate A T width height r) : DelayedTile A :=
  ⟨T,bandOf width,r.base,r.terms,width,height,fun x _ => band_size p T x,v.1,v.2⟩

theorem local_only (p : 0 < width) (v : accurate A T width height r)
    (s : H ∈ Bank.rows T width depth) (x i : I) :
    (Backend.delayed (hotTile p v)).cell H x i =
    if x ∈ H ∧ i ∈ H then
      let q := dotRead x i (r.base x i) (r.terms x)
      ⟨q.value,2+1+1+3+(1+4+4+1+2+1+4+q.cost+1)+1⟩
    else ⟨0,2+1+1+1+1⟩ := by
  rw [Backend.cell]
  split
  next h =>
    obtain ⟨u,t,z⟩ := band_rows s h.2 h.1
    rw [Backend.read_delayed (t:=hotTile p v) t u z]
    rfl
  rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
