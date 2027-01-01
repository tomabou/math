import FastLDMI.Blocking.Flood

/-! Sparse insertion. Both fields are updated only on the first
nonzero visit to a position. A repeated candidate is charged and
cannot duplicate a column in the row list. -/
namespace FastLDMI.Blocking.Emit
open Sparse Forest MM Finset
open Sparse.Step (fee)
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}


abbrev State (K : Type) (n : ℕ) := Forest.Mat K n × Cols n
abbrev Request (K : Type) (n : ℕ) := State K n × (Fin n × Fin n) × K

def blank (K : Type) [Field K] (n : ℕ) : State K n :=
  (fun _ _ => 0,fun _ => (0,[]))

def put (a : State K n) (i j : Fin n) (v : K) : State K n :=
  if a.1 i j = 0 then
    if v = 0 then a else
    (Function.update a.1 i (Function.update (a.1 i) j v),
      Function.update a.2 i ((a.2 i).1+1,j::(a.2 i).2))
  else a

open Step in
def create : Step K n Unit (State K n) :=
  (zero.fill.fill).pair (init.pair nil).fill

open Step in
def save : Step K n (Request K n) (State K n) :=
  let a : Step K n (Request K n) (State K n) := fst
  let b : Step K n (Request K n) ((Fin n × Fin n) × K) := snd
  let i := b.left.left
  let j := b.left.right
  let v := b.right
  let r := a.left.get i
  let u := a.right.get i
  let x := a.left.set i (r.set j v)
  let y := a.right.set i (u.left.inc.pair (j.push u.right))
  (r.get j).zeroTest.cases (v.zeroTest.cases a (x.pair y)) a

theorem create_run : (create (K := K) (n := n) |>.run ()).value = blank K n := by
  rw [Step.value]
  rfl

theorem save_run (a : State K n) (i j : Fin n) (v : K) :
    (save.run (a,(i,j),v)).value = put a i j v := by
  rw [Step.value]
  change (if decide (a.1 i j = 0) then
    if decide (v = 0) then a else
    (Function.update a.1 i (Function.update (a.1 i) j v),
      Function.update a.2 i ((a.2 i).1+1,j::(a.2 i).2))
    else a) = _
  simp only [decide_eq_true_eq,put]

theorem create_le : (create (K := K) (n := n) |>.run ()).cost ≤ 20*fee n :=
  (Step.cost ..).trans (Nat.mul_le_mul_right _ (by
    simp only [create,Step.size,Step.fill,Step.init,Step.nil,Step.zero,
      Step.pair,Step.via,Step.atom,Core.size]
    decide))

theorem save_le (u : Request K n) : (save.run u).cost ≤ 200*fee n :=
  (Step.cost ..).trans (Nat.mul_le_mul_right _ (by
    simp only [save,Step.size,Step.fst,Step.snd,
      Step.get,Step.set,Step.cases,Step.zeroTest,Step.left,Step.right,Step.push,Step.inc,
      Step.pair,Step.via,Step.atom,Core.size]
    decide))

variable {i j : Fin n} {a : State K n} {v : K}

omit [DecidableEq K] in
theorem blank_listed : Listed (blank K n).1 (blank K n).2 :=
  ⟨fun _ => rfl,fun _ => List.nodup_nil,by simp [blank]⟩

theorem put_listed (h : Listed a.1 a.2) (i j : Fin n) (v : K) :
    Listed (put a i j v).1 (put a i j v).2 := by
  unfold put
  split
  · rename_i e
    split
    · exact h
    rename_i z
    constructor
    · intro x
      by_cases b : x = i
      · subst x; simp [h.length]
      simp [Function.update_of_ne b,h.length]
    · intro x
      by_cases b : x = i
      · subst x; simp [h.unique,h.mem,e]
      simp [Function.update_of_ne b,h.unique]
    intro y x
    by_cases b : x = i
    · subst x
      by_cases c : y = j
      · subst y; simp [z]
      simp [c,h.mem]
    simp [Function.update_of_ne b,h.mem]
  exact h

theorem put_mass (a : State K n) (i j : Fin n) (v : K) :
    mass (put a i j v).2 ≤ 1+mass a.2 := by
  unfold put
  split
  · split
    · omega
    simp only [mass]
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun x => (a.2 x).1) (mem_univ i)]
    have p :
        ∑ x ∈ univ.erase i, (Function.update a.2 i ((a.2 i).1+1,j::(a.2 i).2) x).1 =
        ∑ x ∈ univ.erase i, (a.2 x).1 :=
      sum_congr rfl (fun _ m => by rw [Function.update_of_ne (mem_erase.mp m).1])
    rw [p,Function.update_self]; omega
  omega

theorem put_entry (a : State K n) (i j : Fin n) (v : K) (u w : Fin n) :
    (put a i j v).1 u w =
      if i = u ∧ j = w ∧ a.1 u w = 0 then v else a.1 u w := by
  by_cases b : u = i
  · subst u
    by_cases c : w = j
    · subst w; unfold put; split <;> split_ifs <;> simp_all
    unfold put
    split_ifs <;> simp_all
  unfold put
  split_ifs <;> simp_all
end
end FastLDMI.Blocking.Emit
