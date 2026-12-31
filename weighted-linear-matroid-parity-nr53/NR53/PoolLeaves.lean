import NR53.PoolBatch
import NR53.ChoiceSystem

/-! A genuine slot is encoded with the original dimension for the padding guard. Its request still reaches the child with the unpadded test and ID. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Skew Wedge Wedge.Recover
variable {F Y : Type} [Field F]
namespace Pool
variable {x : Pool F} {j N : ℕ} {z v : Mem F} {d : F}
variable [DecidableEq F] {J : Type*} {T : J → ℝ}
variable {X : Type}
open Branch
namespace Requests
variable {U V : Type} {q : Requests F X Y J}

section

abbrev InSlot (F X : Type) := (ℕ × Pool F × X) × ℕ × Mem F
abbrev Action (F Y : Type) := Pick F (Bundle F Y)
abbrev Probe (F X : Type) := X × ℕ × Mem F

variable (q)
def frame (c : q.batch.Call) : Frame F X :=
  ((q.pool c.i,q.raw c.i),c.j,c.z)

def wired (c : q.batch.Call) : InSlot F X :=
  (((q.pool c.i).n,q.pool c.i,q.raw c.i),c.j,c.z)

def live (c : q.batch.Call) := (q.pool c.i).needs c.j c.z = true

def askChild (c : q.batch.Call) : Probe F X :=
  (q.raw c.i,c.j,(q.pool c.i).pull c.j c.z)

def received (c : q.batch.Call) := q.get c.i c.j (q.pool c.i |>.pull c.j c.z)

def fees (c : q.batch.Call) := ((q.pool c.i).t:ℝ)

variable {q}

theorem full_val (c : q.batch.Call) :
    q.batch.larger.localFn c.i c.j c.z = (q.pool c.i).act q.emptyId (q.get c.i) c.j c.z := by
  simp only [Batch.larger,expand,ite_eq_left c.lt]
  rfl

theorem full_cost (c : q.batch.Call) :
    q.fees c + q.price c.i c.j ≤ (q.batch.larger.t c.i:ℝ) + q.batch.larger.fee c.i c.j := by
  simp only [Batch.larger,ite_eq_left c.lt,Nat.cast_add]
  exact add_le_add_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) _

theorem frame_ok (w : ∀ i, (q.pool i).n ≤ (q.pool i).t) :
    Budget q.fees :=
  fun c => Nat.one_le_cast.mpr ((Nat.zero_le _).trans_lt (c.lt.trans_le (w c.i)))

theorem frame_paid (w : ∀ i, (q.pool i).n ≤ (q.pool i).t) :
    Paid F q.wired q.frame q.fees := by
  have x := Fixed.var (F:=F) (X:=InSlot F X)
  exact (x.fst.snd.pair x.snd).paid _ (frame_ok w)

theorem ask_paid (w : ∀ i, (q.pool i).n ≤ (q.pool i).t) :
    Paid F q.wired q.askChild q.fees := by
  have x := frame_paid w
  have p := (x.fst.fst.pair x.snd).seq (paid_pull (frame_ok w)
    (fun c => q.pool c.i) (fun c => c.j) (fun c => c.z) (fun _ => le_rfl))
  exact x.fst.snd.pair (x.snd.fst.pair p)

end

/-! When the guard is false, the program returns the stored initial or empty choice. A true guard scatters exactly the received vector into the slot. -/
section
variable (w : ∀ i, (q.pool i).n ≤ (q.pool i).t)

include w
theorem skip (blank : Fixed F (fun _ : Pool F × X => q.emptyId)) :
    Paid F (fun i : {c // ¬q.live c} => q.wired i)
      (fun i => q.batch.larger.localFn i.val.i i.val.j i.val.z)
      (fun i => q.fees i) := by
  let f := fun i : {c // ¬ q.live c} => i.val
  have b := (frame_ok w).pull f
  have p := (frame_paid w).pull f
  have u := (Fixed.lit (1:F)).pair ((Fixed.lit (0:F)).empty.pair blank)
  have y := p.fst.thenFixed u b
  have m := (p.fst.fst.pair (p.snd.fst.pair (y.fst.pair y.snd.fst))).seq
    (paid_send b (fun i => q.pool (f i).i) (fun i => (f i).j)
      (fun _ => 1) (fun _ _ => 0) (fun _ => le_rfl))
  let S := (Frame F X × Mem F) × Bundle F Y
  have x := Fixed.var (F:=F) (X:=S)
  have a := x.fst.fst
  have k := a.fst.fst.snd.snd.snd
  have g := (k.fst.get a.snd.fst).branch (x.fst.snd.pair x.snd) (k.snd.snd.pair x.snd)
  apply (((p.pair m).pair y).thenFixed g b).congr
  intro i
  rw [full_val i.val,act_eq,ask,ite_eq_right (show ¬ (q.pool i.val.i).needs i.val.j i.val.z =
    true from i.property)]
  rfl

theorem resume :
    Paid F (fun i : {c // q.live c} => (q.wired i,q.received i))
      (fun i => q.batch.larger.localFn i.val.i i.val.j i.val.z)
      (fun i => q.fees i) := by
  let f := fun i : {c // q.live c} => i.val
  have b := (frame_ok w).pull f
  have p := Paid.input (F:=F) (a:=fun i : {c // q.live c} => (q.wired i,q.received i))
    (T:=fun i => q.fees i)
  have r := p.fst.seq ((frame_paid w).pull f)
  have y := p.snd
  have m := (r.fst.fst.pair (r.snd.fst.pair (y.fst.pair y.snd.fst))).seq
    (paid_send b (fun i => q.pool (f i).i) (fun i => (f i).j)
      (fun i => (q.received (f i)).1) (fun i => (q.received (f i)).2.1) (fun _ => le_rfl))
  apply (m.pair y).congr
  intro i
  have a := i.property
  simp only [live,needs,Bool.and_eq_true] at a
  rw [full_val i.val,act,ite_eq_left a.1,ite_eq_right (by simpa using a.2)]
  rfl

end

/-! Physical children are invoked only at tested slots with no empty answer. The selected child request has a smaller height and a budget within its fee. -/
section
variable (a : Port F (InSlot F X) U) (b : Port F (Action F Y) V)
    (ht : J → ℕ) {o : V} {P : Request U V → Prop}

def Children (q : Requests F X Y J) (P : Request U V → Prop)
    (ht : J → ℕ) :=
  ∃ w : {c // q.live c} → Request U V,
    (∀ c, P (w c) ∧ (w c).height < ht c.val.i ∧
      (w c).time ≤ q.price c.val.i c.val.j) ∧
    Paid F (fun c : {c // q.live c} => q.askChild c) (fun c => (w c).arg) (fun c => q.fees c) ∧
    Paid F (fun c : {c // q.live c} => (q.askChild c,(w c).val)) (fun c => q.received c) (fun c => q.fees c)

theorem leaves (blank : Fixed F (fun _ : Pool F × X => q.emptyId))
    (w : ∀ i, (q.pool i).n ≤ (q.pool i).t) (p : ∀ i, 0 < (q.pool i).n)
    (h : q.Children P ht) :
    System F o P (fun c : q.batch.larger.Call => Batch.query a b ht c) := by
  let _ : DecidablePred q.live := fun _ => decEq _ _
  apply Batch.query_system b ht a (fun i => (p i).trans_le (w i)) (q.fixed blank)
  have u := (a.read.fst.snd.pair a.read.snd).seq (fixed_needs (F:=F) (X:=X))
  refine System.test (p:=q.live) u ?_ ?_ ?_
  · intro c
    rw [Batch.query,a.back]
    by_cases g : q.live c
    · exact g.trans (decide_eq_true g).symm
    · exact (Bool.eq_false_iff.mpr g).trans (decide_eq_false g).symm
  · obtain ⟨s,h,k,l⟩ := h
    let f := fun i : {c // q.live c} => i.val
    have d := (frame_ok w).pull f
    have m := (ask_paid w).pull f
    refine System.one d s (fun i => ⟨(h i).1,(h i).2.1⟩)
      (fun i => (add_le_add_right (h i).2.2 _).trans (full_cost i.val)) ?_ ?_
    · exact (a.input _ d).seq (m.seq k)
    · have v := Paid.input (F:=F) (a:=fun i => (q.wired (f i),(s i).val))
        (T:=fun i => q.fees (f i))
      have r := (v.fst.pair (((v.fst.seq m).pair v.snd).seq l)).seq (resume w)
      exact (a.product Port.identity).paid b d r
  · have d := (frame_ok w).pull (fun i : {c // ¬q.live c} => i.val)
    exact System.zero d (fun i => (le_add_of_nonneg_right (q.nn i.val.i i.val.j)).trans
      (full_cost i.val)) (a.paid b d (skip w blank))

end

end Requests
end Pool

end NR53.Substitute
