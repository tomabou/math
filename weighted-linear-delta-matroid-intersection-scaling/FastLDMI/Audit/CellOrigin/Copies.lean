import FastLDMI.Audit.CellOrigin.Replay
import FastLDMI.Execution.Steps.Array

/-!
# Two fresh writes in place of one generic render

The first write makes private scratch for a sweep that modifies entries
in place. The second writes every returned root entry. No input row is
returned by reference from either builder.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}
open Steps (Evaluation)
open Steps.Evaluation Scan.Machine.Code

/-- The two operands of the row/column lookup are the current cursor
values. Two independent array walks install every scalar and row pointer. -/
def copy (d : Axis V) (X : Matrix V V K) : Evaluation (Matrix V V K) :=
  let z := array d fun i => array d fun j => ⟨X i j,[.fetch,.fetch]⟩
  ⟨Matrix.of z.value,z.events⟩

def entry (X : Matrix V V K) (m : V → V) (i j : V) : Evaluation K :=
  let a := m i
  let b := m j
  let e : List Steps.Event := [.fetch,.fetch,.compare,.branch]
  if a = b then ⟨0,e ++ [.literal]⟩ else ⟨X i j,e ++ [.fetch,.fetch]⟩

def paint (d : Axis V) (X : Matrix V V K) (y : Stripe V K) : Evaluation (Store V K) :=
  let L := y.m
  let Q := y.q
  let N := y.nodes
  let z := array d fun i => array d (entry X L i)
  ⟨⟨⟨L,Q,Matrix.of z.value⟩,N⟩,
    [.load,.load,.load] ++ z.events ++ [.store,.store,.store,.store,.store]⟩

omit [DecidableEq V] in
private theorem nested {B : Type} {u : V → V → B} {p : V → V → Evaluation B}
    {n : ℕ} (d : Axis V)
    (h : ∀ i j, (p i j).value = u i j ∧ (p i j).events.length ≤ n) :
    let z := array d fun i => array d (p i)
    z.value = u ∧ z.events.length ≤ 4+d.len*(8+d.len*(n+4)) := by
  have b (i : V) : (array d (p i)).Emits (u i)
      (4 + visits (fun j => (p i j).events.length) d.indices) :=
    array_exact d (fun j => ⟨(h i j).1,rfl⟩)
  obtain ⟨v,w⟩ := array_exact (c:=fun i =>
    4 + visits (fun j => (p i j).events.length) d.indices) d b
  refine ⟨v,w.trans_le ?_⟩
  have c (i : V) : 4 + visits (fun j => (p i j).events.length) d.indices ≤
      4 + d.len*(n+4) :=
    Nat.add_le_add_left (visits_le _ fun j => (h i j).2) _
  have e := visits_le (cost:=fun i =>
    4 + visits (fun j => (p i j).events.length) d.indices) d.indices c
  change 4 + _ ≤ 4 + d.indices.length * (8 + d.indices.length * (n + 4))
  exact Nat.add_le_add_left (e.trans_eq (by unfold LDMI.Axis.len; ring)) _

omit [DecidableEq V] [Field K] in
theorem copy_exact (d : Axis V) (X : Matrix V V K) :
    (copy d X).value = X ∧ (copy d X).events.length ≤ 4+d.len*(8+d.len*6) := by
  obtain ⟨e,b⟩ := nested (p:=fun i j => ⟨X i j,[.fetch,.fetch]⟩) (u:=fun i j => X i j)
    (n:=2) d (fun _ _ => ⟨rfl,le_rfl⟩)
  exact ⟨congrArg (fun a => (Matrix.of a : Matrix V V K)) e,b⟩

theorem entry_exact (X : Matrix V V K) (m : V → V) (i j : V) :
    (entry X m i j).value = Replay.marked m X i j ∧
      (entry X m i j).events.length ≤ 6 := by
  simp only [entry, Replay.marked, Matrix.of_apply]
  split
  · exact ⟨rfl,show 5 ≤ 6 by decide⟩
  · exact ⟨rfl,show 6 ≤ 6 by decide⟩

theorem paint_exact (d : Axis V) (X : Matrix V V K) (y : Stripe V K) :
    (paint d X y).value = (Replay.Code.render d y X).val ∧
    (paint d X y).events.length ≤ 4+d.len*(8+d.len*10)+8 := by
  obtain ⟨v,b⟩ := nested (u:=fun i j => Replay.marked y.m X i j) d (entry_exact X y.m)
  constructor
  · rw [Replay.Code.render_val]
    simp only [paint,v,Replay.snapshot]
    rfl
  change _ ≤ 4 + d.len * (8 + d.len * 10) at b
  simp only [paint,List.length_append,List.length_cons,List.length_nil]
  omega

omit [DecidableEq V] in
private theorem visits_min {c : V → ℕ} (l : List V) {t : ℕ} (h : ∀ i, t ≤ c i) :
    l.length * (t+4) ≤ visits c l := by
  induction l with
  | nil => simp [visits]
  | cons a l ih =>
    rw [visits,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (Nat.add_le_add_right (h a) _) ih

omit [DecidableEq V] in
private theorem minimum {B : Type} (d : Axis V) (f : V → Pulse B) {t : ℕ}
    (h : ∀ i, t ≤ (f i).time) :
    4+d.len*(t+4) ≤ (tab d f).time :=
  Nat.add_le_add_left (visits_min _ (c:=fun i => (f i).time) h) _

theorem load_min (d : Axis V) (X : Matrix V V K) (y : Stripe V K) (i j : V) :
    15 ≤ (Replay.Code.load d y.m X i j).time := by
  simp only [Replay.Code.load,bind_time,Pulse.read,Pulse.equal,test_time,ref_time]
  split <;> decide

theorem render_min (d : Axis V) (X : Matrix V V K) (y : Stripe V K) :
    4 + d.len*(8+d.len*19) + 10 ≤ (Replay.Code.render d y X).time := by
  obtain ⟨_,_,_,w⟩ := root_render d X y
  rw [w]
  have b := minimum d (fun i => tab d (Replay.Code.load d y.m X i))
    (fun i => minimum d (Replay.Code.load d y.m X i) (load_min d X y i))
  simp only [Pulse.fill,bind_time,ref_time]
  nlinarith

/-- The saving also pays for the sequencing edge after the copy. -/
theorem two_writes (d : Axis V) (size : 4 ≤ d.len) (A X : Matrix V V K) (y : Stripe V K) :
    (copy d A).events.length + 1 + (paint d X y).events.length ≤
      (Replay.Code.render d y X).time := by
  nlinarith [(copy_exact d A).2,(paint_exact d X y).2,render_min d X y]

end
end FastLDMI.Audit.CellOrigin
