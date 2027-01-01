import FastLDMI.Grove.Leaves

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {v : Axis V} {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

open scoped Classical

def flags (v : Axis V) (d : Decision V K) (x : Store V K) (u : V → Bool) (i : V) := do
  let g ← read d.group i
  let b ← read x.m i
  let h ← read x.m g
  let e ← equal v b h
  test e (fun _ => ref u) (fun _ => put u g true)

def mergers (v : Axis V) (x : Store V K) (d : Decision V K) := do
  let z ← tab v (fun _ => ref false)
  walk (flags v d x) z v.indices

theorem flags_val (v : Axis V) (d : Decision V K) (x : Store V K) (u : V → Bool)
    (i j : V) :
    (flags v d x u i).val j ↔ u j ∨ d.group i = j ∧ x.m i ≠ x.m j := by
  simp only [flags,bind_val,test_val,Pulse.read,Pulse.put,ref_val,equal,decide_eq_true_eq]
  split
  · grind only
  · by_cases g : d.group i = j
    · subst j; rw [Function.update_self]; grind
    rw [Function.update_of_ne (Ne.symm g)]
    simp [g]

theorem mergers_val (v : Axis V) (x : Store V K) (d : Decision V K) (h : V) :
    (mergers v x d).val h ↔ Many x d h := by
  simp only [mergers,bind_val,tab_val,ref_val,walk_val]
  have a (l : List V) :
      (l.foldl (fun u i => (flags v d x u i).val) (fun _ => false)) h ↔
      ∃ i ∈ l, d.group i = h ∧ x.m i ≠ x.m h := by
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l i ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,flags_val,ih,List.mem_append,
        List.mem_singleton]
      grind only
  rw [a]; simp [v.contains,Many]

theorem mergers_le (v : Axis V) (x : Store V K) (d : Decision V K) :
    (mergers v x d).time ≤ 40*(v.len+1) := by
  unfold mergers
  refine (block (tab_le v (n:=1) (fun _ => le_rfl)) fun _ =>
    walk_le (n:=22) ?_ _ _).trans ?_
  · intro u i
    simp only [flags,bind_time,Pulse.read,equal,test_time,ref_time,Pulse.put]
    split <;> decide
  · unfold Axis.len; omega


end
end FastLDMI.Grove.Code
