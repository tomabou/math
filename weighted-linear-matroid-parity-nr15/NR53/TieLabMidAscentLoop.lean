import NR53.TieLabMidPencilSeat
import NR53.TieLabMidSegment
import NR53.TieLabMidCosted
import NR53.TieLabMidRewind

/-! Charge the signed price shift and the local test at each pair of coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Front
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {z : X → Cabinet F} {v : X → Grid F} {e : X → Segment} {b : X → Bool}
  {i j k : X → ℕ} {U : I → ℝ}

theorem fixed_net (a : Fixed F i) (t : Fixed F j) (g : Fixed F e) (h : Fixed F k) :
    Fixed F (fun x => net (i x) (j x) (e x) (k x)) := by
  have u := g.fst.get h
  have c := t.asInt.minus (g.snd.get u)
  have l := h.lt a
  have r := u.lt a
  have s := (l.xor r).neg
  have w : Fixed F (fun x => decide (decide (k x < i x) = decide ((e x).1 (k x) < i x))) := by
    apply s.congr
    intro x
    cases decide (k x < i x) <;> cases decide ((e x).1 (k x) < i x) <;> decide
  exact Fixed.by_test w c (((Fixed.int 0).minus c).congr (fun _ => zero_sub _))

theorem fixed_rise (h : Fixed F z) (t : Fixed F j) (g : Fixed F e)
    (u : Fixed F b) (l : Fixed F k) :
    Fixed F (fun x =>
      let c := net (Repair.printed (z x)).1.2 (j x) (e x) (k x)
      if b x then (z x).1.1.1.2 (k x) + c else (z x).1.1.1.2 (k x) - c) := by
  have a := h.fst.fst.fst
  have q := fixed_net a.fst.fst.snd t g l
  have p := a.snd.get l
  exact u.branch (p.plus q) (p.minus q)

theorem fixed_focus (h : Fixed F z) (u : Fixed F v) (g : Fixed F e)
    (l : Fixed F i) (r : Fixed F j) :
    Fixed F (fun x =>
      if (Repair.printed (z x)).2.1 (i x) = (Repair.printed (z x)).2.1 (j x) then 0
      else if (e x).1 (i x) = (e x).1 (j x) then v x (i x) (j x) else 0) := by
  have a := h.fst.fst.fst.fst.snd.fst
  exact Fixed.by_test ((a.get l).eq (a.get r)) (.lit 0)
    (Fixed.by_test ((g.fst.get l).eq (g.fst.get r)) ((u.get l).get r) (.lit 0))

/-! Materialize the restricted rectangle and the adjusted fees before an ascent. -/
abbrev EntryFrame (F : Type) := Atlas F × ℕ × ℕ × Segment

theorem paid_turn (r : I → EntryFrame F) :
    Paid F r (fun i =>
      (turn (r i).1.1 (r i).1.2 (r i).2.1 (r i).2.2.1 (r i).2.2.2,(r i).1.2))
      (fun i => visitTime (r i).1.1.1) := by
  let T := fun i => visitTime (r i).1.1.1
  have h : Budget T := fun i => (aspect_bound _).trans (smaller _)
  have g := Fixed.var (F:=F) (X:=EntryFrame F)
  have v := Fixed.var (F:=F) (X:=EntryFrame F × ℕ)
  have z := Fixed.var (F:=F) (X:=(EntryFrame F × ℕ) × ℕ)
  have y := v.fst.snd.snd
  have f := fixed_rise v.fst.fst.fst y.fst y.snd (.bit true) v.snd
  have u := fixed_focus z.fst.fst.fst.fst z.fst.fst.fst.snd z.fst.fst.snd.snd.snd z.fst.snd z.snd
  have m := g.fst.fst.fst.fst.fst.fst
  have s (i) : aspect (Repair.printed (r i).1.1) ≤ T i := smaller _
  have l := m.fst.fst.payTab (.int 0) f r h (fun i => (aspect_box _).2.1.trans (s i))
  have c := m.fst.snd.payRect m.fst.fst u r h (fun i =>
    ⟨(aspect_box _).1.trans (s i),(aspect_box _).2.1.trans (s i),(aspect_box _).2.2.trans (s i)⟩)
  have t := (g.fst.fst.fst.snd.snd.get g.snd.fst).paid r h
  have p := (m.fst.paid r h).pair ((m.snd.fst.paid r h).pair (c.pair t))
  have j := ((Fixed.int 0).pair (g.snd.snd.fst.pair g.fst.fst.fst.fst.snd.snd.snd)).paid r h
  have o := (g.fst.paid r h)
  exact ((((p.pair l).pair j).pair o.fst.fst.snd).pair o.fst.snd).pair o.snd

/-! Undo the temporary fee shift and retain the same visit cost. -/
abbrev ExitFrame (F : Type) := Atlas F × ℕ × Segment

theorem paid_unturn (r : I → ExitFrame F) :
    Paid F r (fun i =>
      (unturn (r i).1.1 (r i).2.1 (r i).2.2,(r i).1.2))
      (fun i => visitTime (r i).1.1.1) := by
  let T := fun i => visitTime (r i).1.1.1
  have h : Budget T := fun i => (aspect_bound _).trans (smaller _)
  have g := Fixed.var (F:=F) (X:=ExitFrame F)
  have v := Fixed.var (F:=F) (X:=ExitFrame F × ℕ)
  have f := fixed_rise v.fst.fst.fst v.fst.snd.fst v.fst.snd.snd (.bit false) v.snd
  have m := g.fst.fst.fst.fst.fst.fst
  have l := m.fst.fst.payTab (.int 0) f r h (fun i => (aspect_box _).2.1.trans (smaller _))
  have o := g.fst.paid r h
  exact (((((m.paid r h).pair l).pair o.fst.fst.fst.snd).pair o.fst.fst.snd).pair
    o.fst.snd).pair o.snd

theorem climb_rate (y : Atlas F) (R T : ℕ) (e : Segment) :
    visitTime (climbUp y R T e).1.1 = visitTime y.1.1 :=
  same_rate (turn y.1 y.2 R T e,y.2) T

/-! Each return includes the complete horizon of ordinary updates. -/
def upCost (y : Atlas F) (T : ℕ) : ℝ := ((T:ℝ)+1)*visitTime y.1.1

theorem visit_le_up (y : Atlas F) (T : ℕ) : visitTime y.1.1 ≤ upCost y T :=
  le_mul_of_one_le_left (zero_le_one.trans ((aspect_bound _).trans (smaller _))) (by simp)

theorem up_pos (y : Atlas F) (T : ℕ) : 1 ≤ upCost y T :=
  ((aspect_bound _).trans (smaller _)).trans (visit_le_up _ _)

theorem paid_climbUp (r : I → EntryFrame F) :
    Paid F r (fun i => climbUp (r i).1 (r i).2.1 (r i).2.2.1 (r i).2.2.2)
      (fun i => upCost (r i).1 (r i).2.2.1) := by
  let T := fun i => upCost (r i).1 (r i).2.2.1
  let y : I → Atlas F := fun i =>
    (turn (r i).1.1 (r i).1.2 (r i).2.1 (r i).2.2.1 (r i).2.2.2,(r i).1.2)
  have t := (paid_turn r).mono (U:=T) (fun i => visit_le_up _ _)
  have p : Paid F r (fun i => sweep (y i)) T := t.seq (paid_sweep y)
  refine (p.pair Paid.input.snd.snd).seq ((paid_unturn _).mono ?_)
  intro i
  exact (same_rate (y i) (r i).2.2.1).le.trans (visit_le_up (r i).1 _)

/-! Iterate in reverse order with an explicit decreasing location. -/
def ascend (T : ℕ) (book : Mem Segment) (R : ℕ) (y : Atlas F) :=
  scan y fun k w => climbUp w (R-1-k) T (book (R-1-k))

theorem ascend_rate (T : ℕ) (book : Mem Segment) (R : ℕ) (y : Atlas F) (k : ℕ) :
    visitTime (ascend T book R y k).1.1 = visitTime y.1.1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (climb_rate _ _ _ _).trans ih

theorem ascend_result (T : ℕ) (book : Mem Segment) (R : ℕ) (y : Atlas F) :
    ascend T book R y R = rewind T book R y := by
  have h (k : ℕ) (w : k ≤ R) :
      rewind T book (R-k) (ascend T book R y k) = rewind T book R y := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have e := ih (Nat.le_of_succ_le w)
      rw [show R-k = (R-1-k)+1 by omega,rewind] at e
      rw [show R-(k+1) = R-1-k by omega]
      exact e
  have q := h R le_rfl
  rw [Nat.sub_self,rewind] at q
  exact q

/-! The stack of deferred trials is discharged in a bounded loop. -/
abbrev ReturnFrames (F : Type) := Atlas F × ℕ × ℕ × Mem Segment

def returnCost (y : Atlas F) (R T : ℕ) : ℝ := ((R:ℝ)+1)*upCost y T

theorem paid_rewind (r : I → ReturnFrames F) :
    Paid F r (fun i => rewind (r i).2.2.1 (r i).2.2.2 (r i).2.1 (r i).1)
      (fun i => returnCost (r i).1 (r i).2.1 (r i).2.2.1) := by
  let R := fun i => (r i).2.1
  let T := fun i => (r i).2.2.1
  let B := fun i => (r i).2.2.2
  let y := fun i => (r i).1
  let s := fun i => ascend (T i) (B i) (R i) (y i)
  have v : Budget (fun i => upCost (y i) (T i)) := fun i => up_pos _ _
  have h : Budget (fun i => returnCost (y i) (R i) (T i)) := fun i =>
    one_le_mul_of_one_le_of_one_le (by simp) (v i)
  refine (Paid.loop (s:=s) (n:=R) h v 1 ?_ Paid.input.snd.fst Paid.input.fst ?_).congr
    (fun i => ascend_result _ _ _ _)
  · intro i
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (v.nonneg i)
  have q := Fixed.var (F:=F) (X:=(ReturnFrames F × ℕ) × Atlas F)
  have l := q.fst.fst.snd
  have d := (l.fst.dec (.num 1)).dec q.fst.snd
  have g := q.snd.pair (d.pair (l.snd.fst.pair (l.snd.snd.get d)))
  let z := fun j : Tick R => ((r j.1,j.2.val),s j.1 j.2.val)
  refine (g.paid z (v.pull (fun j : Tick R => j.1))).seq ((paid_climbUp _).mono ?_)
  intro j
  exact (congrArg (fun t => ((T j.1:ℝ)+1)*t)
    (ascend_rate (T j.1) (B j.1) (R j.1) (y j.1) j.2.val)).le

end NR53.Repair.Actual.Middle
