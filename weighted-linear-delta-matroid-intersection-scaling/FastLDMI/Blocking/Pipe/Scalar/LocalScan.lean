import FastLDMI.Blocking.Pipe.Scalar.LocalDot

/-! Gated diagonal sweep. Entries outside the mask are initialized to zero without reading the table. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

namespace Backend
variable (b : Backend A)

theorem region_cost (x : I) : (b.region x).card * (b.height+1) ≤ b.work := by
  cases b with
  | resident => simp [region,work]
  | delayed t =>
    rw [region,work,height]
    split
    next h => exact Nat.mul_le_mul_right _ (t.narrow _ h)
    simp

theorem read_time (x i : I) :
    (b.read x i).cost ≤ 21 + if i ∈ b.region x then 15*b.height else 0 := by
  cases b with
  | resident => simp [read,region]
  | delayed t =>
    simp only [read,region,height]
    split
    next g =>
      rw [if_pos g.1,if_pos (mem_filter.mpr g.2)]
      simp only [dotRead_time]
      have v := t.shallow _ g.1
      omega
    simp only;omega

def cell (H : Finset I) (x i : I) : Result K :=
  if x ∈ H ∧ i ∈ H then
    let y := b.read x i
    ⟨y.value,2+1+1+3+y.cost+1⟩
  else ⟨0,2+1+1+1+1⟩

def scan (H : Finset I) (x : I) : List I → Result (I → K)
  | [] => ⟨0,1+1+1⟩
  | i::is =>
    let t := scan H x is
    let s := cell b H x i
    ⟨Function.update t.value i s.value,1+1+1+4+t.cost+4+s.cost+1+1⟩

def gather (d : Axis I) (H : Finset I) (x : I) :=
  let t := b.scan H x d.indices
  Result.mk t.value (1+1+1+4+t.cost)

theorem cell_value (H : Finset I) (x i : I) : (b.cell H x i).value = block H A x i := by
  unfold cell block
  split <;> simp only [read_value]

theorem gather_value (d : Axis I) (H : Finset I) (x : I) :
    (b.gather d H x).value = block H A x := by
  funext i
  suffices ∀ xs : List I, i ∈ xs → (b.scan H x xs).value i = block H A x i from
    this _ (d.contains i)
  intro xs h
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    by_cases e : i = j
    · subst j;simp [scan,cell_value]
    simp only [scan,Function.update_of_ne e]
    exact ih ((List.mem_cons.mp h).resolve_left e)

theorem scan_cost (H : Finset I) (x : I) (xs : List I) :
    (b.scan H x xs).cost ≤ 3+45*xs.length+
      (xs.filter (fun i => decide (i ∈ b.region x))).length*(15*b.height) := by
  induction xs with
  | nil => simp [scan]
  | cons i xs ih =>
    have c := b.read_time x i
    by_cases g : i ∈ b.region x <;>
      simp [scan,g,cell,Nat.add_mul] at c ⊢ <;> split <;> dsimp only <;> omega

theorem gather_cost (d : Axis I) (H : Finset I) (x : I) :
    (b.gather d H x).cost ≤ 10+45*d.len+15*b.work := by
  let f := fun i => decide (i ∈ b.region x)
  have t := b.scan_cost H x d.indices
  have s : (d.indices.filter f).length ≤ (b.region x).card := by
    rw [← List.toFinset_card_of_nodup (d.nodup.filter f)]
    exact card_le_card fun i h => of_decide_eq_true (List.mem_filter.mp
      (List.mem_toFinset.mp h)).2
  have z := (Nat.mul_le_mul_right (b.height+1) s).trans (b.region_cost x)
  have h : (d.indices.filter f).length*(15*b.height) ≤ 15*b.work := by
    rw [show (d.indices.filter f).length*(15*b.height) =
      15*((d.indices.filter f).length*b.height) by ring]
    rw [Nat.mul_add] at z
    omega
  simp only [gather,Axis.len,f] at h ⊢
  omega

end Backend

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
