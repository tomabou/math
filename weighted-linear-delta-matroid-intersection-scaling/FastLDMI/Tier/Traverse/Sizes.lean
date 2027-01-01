import FastLDMI.Tier.Traverse.State

/-! # Computing all component cardinalities in linear time -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Traverse
open Polar Arbor Unroll Inventory Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}

variable {x y : State V K} {t : Policy} {z : View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}

def increment (i : V) (b : V → ℕ) : Pulse (V → ℕ) := do
  let k ← read b i
  let v ← plus 1 k
  Pulse.put b i v

def totals (r : Axis V) (m : V → V) : Pulse (V → ℕ) := do
  let b ← tab r (fun _ => ref (0 : ℕ))
  roll r.indices (Pulse.read m) b increment

omit [Fintype V] in
theorem increment_val (i j : V) (b : V → ℕ) :
    (increment i b).val j = (if i = j then 1 else 0)+b j := by
  by_cases e : i = j
  · subst j; simp [increment,Pulse.read,plus,Pulse.put]
  simp [increment,Pulse.read,plus,Pulse.put,e,Ne.symm e]

omit [Fintype V] in
theorem totals_time (r : Axis V) (m : V → V) :
    (totals r m).time ≤ 8+r.len*30 := by
  have p := tab_le r (p:=fun _ => ref (0 : ℕ)) (n:=1) (fun _ => le_rfl)
  have j (i : V) (b : V → ℕ) : (increment i b).time ≤ 16 := by
    simp [increment,Pulse.read,plus,Pulse.put]
  rw [totals,bind_time]
  exact (Nat.add_le_add (Nat.add_le_add_right p _) (roll_le _ _ _ (n:=3) (fun _ => le_rfl)
    j)).trans (by change 4+r.len*5+1+(3+r.len*25) ≤ _; omega)

theorem totals_val (r : Axis V) (m : V → V) (h : V) :
    (totals r m).val h = size (fun i => m i = h) := by
  have e : r.indices.toFinset = univ := by ext; simp [r.contains]
  rw [size,Finset.card_eq_sum_ones,Finset.sum_filter]
  have k : (∑ i : V, if m i = h then 1 else (0 : ℕ)) =
      (r.indices.map (fun i => if m i = h then 1 else (0 : ℕ))).sum := by
    rw [← e,List.sum_toFinset _ r.nodup]
  suffices (totals r m).val h =
      (r.indices.map (fun i => if m i = h then 1 else (0 : ℕ))).sum by
    rw [this,← k]
    exact sum_congr rfl (fun i _ => by by_cases g : m i = h <;> simp [g])
  simp only [totals,bind_val,tab_val,ref_val,roll_val,Pulse.read]
  generalize r.indices = b
  induction b with
  | nil => simp
  | cons i b ih =>
    rw [List.foldr_cons,List.map_cons,List.sum_cons,increment_val,ih]

def authorize (t : Policy) (u : V → ℤ) (b : V → ℕ) (h : V) (l : ℤ) : Pulse Bool := do
  let n ← read b h
  let m ← ref t.threshold
  let a ← Pulse.le m n
  test a (fun _ => do
    let s ← ref t.limit
    Pulse.cases s (fun _ => ref true) fun v => do
      let k ← read u h
      let j ← intAdd k l
      intLE j v) (fun _ => ref true)

omit [DecidableEq V] [Fintype V] in
theorem authorize_time (t : Policy) (u : V → ℤ) (b : V → ℕ) (h : V) (l : ℤ) :
    (authorize t u b h l).time ≤ 32 := by
  simp only [authorize,bind_time,ref_time,ref_val,test_time,cases_time,
    Pulse.read,Pulse.le,intAdd,intLE]
  split <;> first | split <;> decide | decide

omit [Field K] in
theorem authorize_val (r : Axis V) (t : Policy) (x : State V K) (h : V) (l : ℤ) :
    (authorize t x.depth (totals r x.m).val h l).val ↔ Allowed t x h l := by
  simp only [authorize,bind_val,ref_val,test_val,cases_val,Pulse.read,Pulse.le,
    intAdd,intLE,totals_val,Allowed,Policy.within,decide_eq_true_eq]
  change _ ↔ t.threshold ≤ size (fun i => x.m i = h) → _
  cases t.limit <;> split <;> simp_all

end
end FastLDMI.Tier.Traverse
