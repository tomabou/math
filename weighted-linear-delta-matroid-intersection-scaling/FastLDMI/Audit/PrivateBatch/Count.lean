import FastLDMI.Audit.CellOrigin.Copies

/-! # Exact event counts for generic and specialized rendering

The statistic is a mathematical count of ordered pairs visited in the
double loop. It is not used by either procedure for control or pricing.
-/

open LDMI Matrix
namespace FastLDMI.Audit.PrivateBatch
open CellOrigin Arbor Unroll Steps Steps.Evaluation
open Scan.Machine.Code (visits)
noncomputable section

variable {B V K : Type}

def separate [DecidableEq V] (m : V → V) (i j : V) :=
  if m i = m j then 0 else 1

def apart [DecidableEq V] (v : Axis V) (m : V → V) : ℕ :=
  (v.indices.map fun i => (v.indices.map (separate m i)).sum).sum

private theorem linear {c z : V → ℕ} {a b : ℕ}
    (h : ∀ i, c i = a + b*z i) (l : List V) :
    visits c l = l.length*(a+4)+b*(l.map z).sum := by
  induction l with
  | nil => simp [visits]
  | cons i l ih =>
    rw [visits,h,ih,List.map_cons,List.sum_cons,List.length_cons]
    ring

private theorem nested {c z : V → V → ℕ} {a b : ℕ} (v : Axis V)
    (h : ∀ i j, c i j = a + b*z i j) :
    4 + visits (fun i => 4+visits (c i) v.indices) v.indices =
      4 + v.len*(8+v.len*(a+4))+b*(v.indices.map fun i => (v.indices.map (z i)).sum).sum := by
  have e (i : V) : 4 + visits (c i) v.indices =
      (4 + v.len*(a+4)) + b * (v.indices.map (z i)).sum := by
    rw [linear (z:=z i) (h i)]
    exact (Nat.add_assoc _ _ _).symm
  rw [linear (z:=fun i => (v.indices.map (z i)).sum) e]
  unfold Axis.len
  ring

private theorem twoArrays (v : Axis V) (p : V → V → Evaluation B)
    {z : V → V → ℕ} {a b : ℕ} (h : ∀ i j, (p i j).events.length = a + b*z i j) :
    (array v fun i => array v (p i)).events.length =
      4+v.len*(8+v.len*(a+4))+b*(v.indices.map fun i => (v.indices.map (z i)).sum).sum := by
  have inner (i : V) : (array v (p i)).Emits (fun j => (p i j).value)
      (4 + visits (fun j => (p i j).events.length) v.indices) :=
    array_exact v (fun j => ⟨rfl,rfl⟩)
  exact (array_exact (c:=fun i => 4+visits (fun j => (p i j).events.length) v.indices)
    v inner).2.trans (nested (c:=fun i j => (p i j).events.length) v h)

theorem copy_time (v : Axis V) (A : Matrix V V K) :
    (copy v A).events.length = 4+v.len*(8+v.len*6) := by
  have e := twoArrays v (fun i j => ⟨A i j,[.fetch,.fetch]⟩)
    (z:=fun _ _ => 0) (a:=2) (b:=0) (fun _ _ => rfl)
  rw [zero_mul,Nat.add_zero] at e
  exact e

variable [DecidableEq V] [Field K]
theorem paint_time (v : Axis V) (X : Matrix V V K) (y : Stripe V K) :
    (paint v X y).events.length = 12+v.len*(8+v.len*9)+apart v y.m := by
  have c (i j : V) : (entry X y.m i j).events.length = 5+1*separate y.m i j := by
    simp only [entry,separate]
    split <;> rfl
  have e := twoArrays v (entry X y.m) (z:=separate y.m) (a:=5) (b:=1) c
  change _ = 4+v.len*(8+v.len*9)+1*apart v y.m at e
  simp only [paint,List.length_append,List.length_cons,List.length_nil,e,one_mul]
  omega

theorem render_time (v : Axis V) (X : Matrix V V K) (y : Stripe V K) :
    (Replay.Code.render v y X).time = 14+v.len*(8+v.len*19)+6*apart v y.m := by
  have c (i j : V) :
      (Replay.Code.load v y.m X i j).time = 15+6*separate y.m i j := by
    simp only [Replay.Code.load,Pulse.bind_time,Pulse.read,Pulse.equal,
      Pulse.test_time,Pulse.ref_time,separate,decide_eq_true_eq]
    split <;> rfl
  have e := nested (c:=fun i j => (Replay.Code.load v y.m X i j).time)
    (z:=separate y.m) (a:=15) (b:=6) v c
  change _ = 4+v.len*(8+v.len*19)+6*apart v y.m at e
  simp only [Replay.Code.render,Pulse.bind_time,Pulse.ref_val,Pulse.ref_time,
    Pulse.tab,e]
  omega

/-- The specialized paint and private copy include the extra sequencing edge. -/
theorem reconcile (v : Axis V) (A X : Matrix V V K) (y : Stripe V K) :
    (copy v A).events.length + 1 + (paint v X y).events.length +
      (4*v.len^2 + 5*apart v y.m) = (Replay.Code.render v y X).time + (8*v.len+3) := by
  rw [copy_time,paint_time,render_time]
  ring


end
end FastLDMI.Audit.PrivateBatch
