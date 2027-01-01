import FastLDMI.Hunt.Save

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

structure Order (C : Finset V) (l : List V) : Prop where
  nodup : l.Nodup
  mem : ∀ i, i ∈ l ↔ i ∈ C

theorem Order.length (u : Order C l) : l.length = C.card := by
  rw [← List.toFinset_card_of_nodup u.nodup,show l.toFinset = C by ext; simp [u.mem]]

def overwrite {A : Type} (b : V → A) (j : V) (x : A) := put b j x

theorem overwrite_val {A : Type} (b : V → A) (j : V) (x : A) :
    (overwrite b j x).val = fun k => if k = j then x else b k := by
  change Function.update b j x = _
  funext k; by_cases z : k = j
  · subst k; simp
  · rw [Function.update_of_ne z,if_neg z]

def wake (d : Axis V) (m : V → V) (l : List V) (t : State V K) (i : V) := do
  let h ← read m i
  let p ← read t.seen h
  let b ← test p (fun _ => ref h) (fun _ => ref i)
  let k ← test p (fun _ => ref Kind.full) (fun _ => ref Kind.pin)
  let f ← edit l t.tag (fun j z => do
    let a ← read m j
    let e ← equal d a h
    test e (fun _ => ref b) (fun _ => ref z))
  let g ← overwrite t.kind b k
  pack f g t.stamp t.side t.coeff t.seen t.first t.last

def merge (d : Axis V) (l : List V) (t : State V K) (i j : V) := do
  let a ← read t.tag i
  let b ← read t.tag j
  let f ← edit l t.tag (fun _ z => do
    let e ← equal d z a
    test e (fun _ => ref b) (fun _ => ref z))
  let g ← overwrite t.kind b .full
  pack f g t.stamp t.side t.coeff t.seen t.first t.last

theorem wake_le (d : Axis V) (m : V → V) (l : List V) (t : State V K) (i : V) :
    (wake d m l t i).time ≤ 64*(l.length+1) := by
  unfold wake
  refine (block (le_refl 3) fun _ => block (le_refl 3) fun p =>
    block (n:=3) ?_ fun _ => block (n:=3) ?_ fun _ =>
    block (edit_le (n:=11) ?_ _ _) fun _ => block (le_refl 4) fun _ => (pack_time ..).le
    ).trans ?_ <;> intros <;>
    try simp only [test_time,ref_time,bind_time,Pulse.read,equal,ite_self]
  all_goals omega

theorem merge_le (d : Axis V) (l : List V) (t : State V K) (i j : V) :
    (merge d l t i j).time ≤ 48*(l.length+1) := by
  unfold merge
  refine (block (le_refl 3) fun _ => block (le_refl 3) fun _ =>
    block (edit_le (n:=7) ?_ _ _) fun _ => block (le_refl 4) fun _ => (pack_time ..).le
    ).trans ?_ <;> intros <;> try simp only [test_time,ref_time,bind_time,equal,ite_self]
  all_goals omega

theorem wake_val (d : Axis V) (o : Order C l) (r : Range D C)
    (p : i ∈ C) (t : State V K) : (wake d D.hub l t i).val = t.wake D i := by
  simp only [wake,bind_val,Pulse.read,test_val,ref_val,overwrite_val,pack_val,State.wake]
  congr 1
  funext j
  simp only [edit_val o.nodup,bind_val,Pulse.read,equal,test_val,decide_eq_true_eq,ref_val,o.mem]
  split
  · rfl
  · rename_i z
    have ne : D.hub j ≠ D.hub i := fun h =>
      z (((r.isolated j z).symm.trans h).symm ▸ r.closed i p)
    rw [if_neg ne]

theorem merge_val (d : Axis V) (o : Order C l) (u : Local t C)
    (p : t.active i) (j : V) : (merge d l t i j).val = t.merge i j := by
  simp only [merge,bind_val,Pulse.read,overwrite_val,pack_val,State.merge,State.join]
  congr 1
  funext k
  simp only [edit_val o.nodup,bind_val,equal,test_val,decide_eq_true_eq,ref_val,o.mem]
  split
  · rfl
  · rename_i z
    have ne : t.tag k ≠ t.tag i := fun h =>
      p ((State.has_tag h.symm).1.trans (u k z))
    rw [if_neg ne]


end
end FastLDMI.Hunt.Code
