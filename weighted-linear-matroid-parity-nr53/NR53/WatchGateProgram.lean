import NR53.WatchHeadPair
import NR53.ReserveGrants
import NR53.GateNextRead

/-! Both flags reuse the same paid predicate program. Specialization to a physical group desk pays for the depth of its directory. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reserve.Head
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*}
  {i j k n : ℕ} {d : Ids} {f : ℕ → Bool}
variable {T : X → ℝ} {g : X → ℕ → Bool} {z : X} {s : Sides}

theorem paid_advance (b : Budget T)
    (p : Paid F id (fun j : X × ℕ => g j.1 j.2) (fun j => T j.1)) :
    Paid F id (advance g) (total g T) := by
  let q := paid_move b p
  let v := Fixed.var (F:=F) (X:=Both X)
  let l := fun x : Both X => ((x.1.1,x.1.2.1.1),x.2.1)
  let r := fun x : Both X => ((x.1.1,x.1.2.2.1),x.2.2)
  have a : Fixed F l := (v.fst.fst.pair v.fst.snd.fst.fst).pair v.snd.fst
  have d : Fixed F r := (v.fst.fst.pair v.fst.snd.snd.fst).pair v.snd.snd
  have e (x : Both X) : total g T x = fee g T (l x) + fee g T (r x) := by
    rw [total,work,Nat.cast_add,add_mul]
    rfl
  have z (x : Both X) (m : Query X) := (zero_le_one.trans (b _)).trans (fee_one g b m)
  have u := (a.paid id (fun x => (b _).trans (fee_one g b (l x)))).seq (q.pull l)
  have w := (d.paid id (fun x => (b _).trans (fee_one g b (r x)))).seq (q.pull r)
  exact (u.snd.mono (U:=total g T) (fun x => by rw [e];exact le_add_of_nonneg_right (z x _))).pair
    (w.snd.mono (fun x => by rw [e];exact le_add_of_nonneg_left (z x _)))

/-! A single call takes both waiting lists and a physical order index. There is no flag supplied by the specification. -/
section
open OrderTree PriorityTree

abbrev Probe (X : Type) := ((ℕ × OrderTree.Log.Book) × Board × ℕ) × Both X

def message (x : Probe X) (a : Pointers) : OrderTree.Log.Gate :=
  (x.1.1,x.1.2.1,x.1.2.2,decide (a.2 < x.2.1.2.2.1.1),decide (a.1 < x.2.1.2.1.1.1))

def choose (g : X → ℕ → Bool) (x : Probe X) :=
  let a := advance g x.2
  (a,OrderTree.Log.halt (message x a))

def rate (g : X → ℕ → Bool) (T : X → ℕ) (x : Probe X) :=
  work x.2.2 (advance g x.2) * T x.2.1.1 + OrderTree.access x.1.1.1

theorem fixed_message (F X : Type) [Field F] [DecidableEq F] :
    Fixed F (fun x : Probe X × Pointers => (x.2,message x.1 x.2)) := by
  have v := Fixed.var (X:=Probe X × Pointers) (F:=F)
  let u := v.fst.fst
  let q := v.fst.snd.fst.snd
  exact v.snd.pair (u.fst.pair (u.snd.fst.pair (u.snd.snd.pair
    ((v.snd.snd.lt q.snd.fst.fst).pair (v.snd.fst.lt q.fst.fst.fst)))))

/-! Each probe pays the advances of both pointers, their final tests, and logarithmic access to the three order trees. -/
theorem paid_choose {T : X → ℕ} (b : Budget (fun x => (T x:ℝ)))
    (p : Paid F id (fun j : X × ℕ => g j.1 j.2) (fun j => (T j.1:ℝ))) :
    Paid F id (choose g) (fun x => (rate g T x:ℝ)) := by
  let U := fun x : Probe X => (rate g T x:ℝ)
  have l (x : Probe X) : (OrderTree.access x.1.1.1:ℝ) ≤ U x :=
    Nat.cast_le.mpr (Nat.le_add_left ..)
  have h : Budget U := fun x => (access_budget (fun _ : Probe X => x.1.1.1) x).trans (l x)
  have u := (Paid.input.snd.seq ((paid_advance b p).pull (fun x : Probe X => x.2))).mono
    (U:=U) (fun x => by
      change _ ≤ (rate g T x:ℝ)
      rw [rate,Nat.cast_add,Nat.cast_mul]
      exact le_add_of_nonneg_right (by positivity))
  have v := (Paid.input.pair u).thenFixed (fixed_message F X) h
  have y := ((OrderTree.Log.paid_halt F).pull (fun x : Probe X =>
    message x (advance g x.2))).mono (U:=U) l
  exact v.seq (Paid.input.fst.pair (Paid.input.snd.seq y))

end

end NR53.Reserve.Head
