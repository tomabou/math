import FastLDMI.Hunt.Output
import FastLDMI.Pulse.Sum

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

def count (m : V → V) (C : Finset V) (j : V) := (C.filter fun i => m i = j).card

def Largest (m : V → V) (C : Finset V) (h : V) := ∀ j, count m C j ≤ count m C h

def increment (m : V → V) (a : V → ℕ) (i : V) := do
  let b ← read m i
  let x ← read a b
  let y ← plus x 1
  put a b y

def counts (d : Axis V) (m : V → V) (l : List V) := do
  let x ← tab d (fun _ => ref 0)
  walk (increment m) x l

def better (a : V → ℕ) (i j : V) := do
  let x ← read a i
  let y ← read a j
  let b ← le x y
  test b (fun _ => ref j) (fun _ => ref i)

def largest (d : Axis V) (m : V → V) (l : List V) (h : V) := do
  let a ← counts d m l
  walk (better a) h d.indices

theorem counts_val (d : Axis V) (m : V → V) (u : Order C l) :
    (counts d m l).val = count m C := by
  simp only [counts,bind_val,tab_val,ref_val,walk_val]
  rw [← show l.toFinset = C by ext i; simp [u.mem]]
  have y := u.nodup
  clear u
  induction l using List.reverseRecOn with
  | nil => funext j; simp [count]
  | append_singleton l i ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.toFinset_append,
      List.toFinset_cons,List.toFinset_nil,union_comm _ (insert i ∅),insert_union,empty_union]
    obtain ⟨p,_,r⟩ := List.nodup_append.mp y
    have b : i ∉ l.toFinset := fun h =>
      r i (List.mem_toFinset.mp h) i List.mem_cons_self rfl
    rw [ih p]
    funext j
    simp only [increment,bind_val,Pulse.read,plus,put,count,filter_insert]
    by_cases t : j = m i
    · subst j; rw [Function.update_self,if_pos rfl,card_insert_of_notMem]
      exact fun p => b (mem_filter.mp p).1
    · rw [Function.update_of_ne t,if_neg (Ne.symm t)]; rfl

theorem best_val (a : V → ℕ) (h : V) (l : List V) :
    ∀ i ∈ l, a i ≤ a (walk (better a) h l).val := by
  simp only [walk_val]
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l i ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.mem_append,List.mem_singleton,
      better,bind_val,Pulse.read,le,test_val,ref_val,decide_eq_true_eq] at *
    intro j z
    rcases z with b|rfl
    · have := ih j b; split <;> omega
    · split <;> omega

theorem largest_ok (d : Axis V) (m : V → V) (u : Order C l) (h : V) :
    Largest m C (largest d m l h).val := by
  intro j; rw [largest,bind_val,counts_val d m u]
  exact best_val _ _ _ j (d.contains j)

theorem largest_le (d : Axis V) (m : V → V) (u : Order C l) (h : V) :
    (largest d m l h).time ≤ 60*(d.len+1) := by
  have y : l.length ≤ d.len := by rw [u.length,Axis.length_eq]; exact card_le_univ _
  unfold largest counts
  refine (block (block (tab_le d (n:=1) fun _ => le_rfl) fun _ =>
    walk_le (n:=16) (fun _ _ => le_rfl) _ _) fun _ =>
    walk_le (n:=15) ?_ _ _).trans ?_
  · intros; simp [better,Pulse.read,le,test_time]
  · unfold Axis.len at *; omega

theorem order_collect (d : Axis V) (C : Finset V) : Order C (collect d C).val := by
  rw [collect_val]
  exact ⟨d.nodup.filter _,by intro i; simp [d.contains]⟩


end
end FastLDMI.Hunt.Code
