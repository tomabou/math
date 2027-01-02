import NR53.Deck
import NR53.FixedLogic

/-! Both selected headers and all matching directions are compiled as scalar scans. No simultaneous test of a grade vector is permitted. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute
variable {F : Type} [Field F]
namespace Deck
variable {x : Deck} {b : Bool} {i k j u : ℕ}
variable [DecidableEq F] {I : Type*} {T : I → ℝ} {X : Type}

section

theorem same {p q : X → Bool} (a : Fixed F p) (d : Fixed F q) :
    Fixed F (fun i => decide (p i = q i)) :=
  ((a.xor d).neg).congr (fun i => by cases p i <;> cases q i <;> rfl)

theorem fixed_fits {v : X → Deck} {s r : X → ℕ}
    (a : Fixed F v) (d : Fixed F s) (e : Fixed F r) :
    Fixed F (fun i => (v i).fits (s i) (r i)) := by
  have y := a.snd.get d
  have z := a.snd.get e
  exact (((y.fst.snd.snd.both z.fst.snd.snd).both
     (same y.fst.snd.fst z.fst.snd.fst)).both (y.snd.fst.eq z.snd.fst)).both
       (y.snd.snd.fst.sameInt z.snd.snd.fst)

structure Limit (x : Deck) (b : Bool) (t : ℝ) : Prop where
  one : 1 ≤ t
  size : (x.1:ℝ) ≤ t
  count : (x.t b:ℝ) ≤ t
  scan : (x.n b:ℝ)*(x.1+1:ℝ) ≤ t

theorem Limit.heads {t : ℝ} (w : Limit x b t) : (x.n b:ℝ) ≤ t :=
  le_trans (Nat.cast_le.mpr (Nat.le_add_right (x.n b) (x.tail b))) w.count

variable (d : I → Deck) (w : ∀ i, Limit (d i) b (T i))
include w

theorem paid_heads : Paid F d (fun i => (d i).heads b) T := by
  have a := Fixed.var (F:=F) (X:=Deck)
  have r := Fixed.var (F:=F) (X:=Deck × ℕ)
  have u := r.fst.snd.get r.snd
  exact a.fst.enumerate (u.fst.fst.both (same u.fst.snd.fst (.bit b))) d
    (fun i => (w i).one) (fun i => (w i).size)

theorem paid_groups : Paid F d (fun i => (d i).groups b) T := by
  have h : Budget T := fun i => (w i).one
  have g := paid_heads (F:=F) d w
  let cost : I → ℝ := fun i => (d i).1+1
  let n := fun i => (d i).n b
  have u : Budget cost := fun i => le_add_of_nonneg_left (Nat.cast_nonneg _)
  have a := Fixed.var (F:=F) (X:=Deck × Ids)
  have s := Fixed.var (F:=F) (X:=(Deck × Ids) × ℕ)
  have v := Fixed.var (F:=F) (X:=((Deck × Ids) × ℕ) × ℕ)
  apply (Paid.input.pair g).seq
  refine Paid.tabulate (n:=n) (U:=cost) (f:=fun i => (d i).group b) h u 1
    (fun i => by simpa using (w i).scan) (a.snd.fst.paid _ h)
    (((Fixed.num 0).pair (Fixed.num 0).empty).paid _ h) ?_
  exact s.fst.fst.fst.enumerate
    (fixed_fits v.fst.fst.fst (v.fst.fst.snd.snd.get v.fst.snd) v.snd) _
    (fun i => u i.1) (fun i => le_add_of_nonneg_right zero_le_one)

end

/-! Pay for concatenation and for every component of each candidate array. Selection handles and addresses can be read directly in the following stage. -/
section
variable (d : I → Deck) (w : ∀ i, Limit (d i) b (T i))

include w

theorem paid_records : Paid F d (fun i => (d i).records b) T := by
  have a := Fixed.var (F:=F) (X:=ℕ × Mem Ids)
  have r := Fixed.var (F:=F) (X:=(ℕ × Mem Ids) × ℕ)
  have q := Fixed.var (F:=F) (X:=((ℕ × Mem Ids) × ℕ) × ℕ)
  apply ((paid_heads d w).fst.pair (paid_groups d w)).seq
  refine Concat.paid a.fst (r.fst.snd.get r.snd).fst ((Fixed.num 0).pair (.num 0))
    (q.fst.snd.pair (((q.fst.fst.snd.get q.fst.snd).snd).get q.snd)) _
    (fun i => (w i).one) 1 ?_
  intro i
  have h := (w i).count
  rw [t,serial,Nat.cast_add] at h
  simp only [Nat.cast_one,one_mul]; exact h

abbrev Bound := Deck × Ids × Concat.Chunk (ℕ × ℕ)

omit w in
theorem fixed_slot : Fixed F (fun p : Bound × ℕ =>
    if p.2 < p.1.2.1.1 then p.2 else (p.1.2.2.2 (p.2-p.1.2.1.1)).1) := by
  have a := Fixed.var (F:=F) (X:=Bound × ℕ)
  exact (a.snd.lt a.fst.snd.fst.fst).by_test a.snd
    (a.fst.snd.snd.snd.get (a.snd.dec a.fst.snd.fst.fst)).fst

omit w in
theorem fixed_pos : Fixed F (fun p : Bound × ℕ =>
    if p.2 < p.1.2.1.1 then p.1.2.1.2 p.2 else (p.1.2.2.2 (p.2-p.1.2.1.1)).2) := by
  have a := Fixed.var (F:=F) (X:=Bound × ℕ)
  exact (a.snd.lt a.fst.snd.fst.fst).by_test (a.fst.snd.fst.snd.get a.snd)
    (a.fst.snd.snd.snd.get (a.snd.dec a.fst.snd.fst.fst)).snd

theorem paid_pool : Paid F d (fun i => (d i).pool b F) T := by
  have h : Budget T := fun i => (w i).one
  let v := fun i => (d i,(d i).heads b,(d i).records b)
  have a := Fixed.var (F:=F) (X:=Bound)
  have r := Fixed.var (F:=F) (X:=Bound × ℕ)
  have head := r.fst.fst.snd.get (r.fst.snd.fst.snd.get r.snd)
  have n := a.snd.fst.fst
  have t := n.inc a.snd.snd.fst
  have start := (r.snd.lt r.fst.snd.fst.fst).by_test head.fst.snd.snd.neg
    (fixed_pos.eq (r.fst.snd.fst.snd.get fixed_slot))
  apply (Paid.input.pair ((paid_heads d w).pair (paid_records d w))).seq
  have w₁ : ∀ i, ((d i).t b:ℝ) ≤ T i := fun i => (w i).count
  have w₂ : ∀ i, ((d i).n b:ℝ) ≤ T i := fun i => (w i).heads
  exact ((n.pair t).paid v h).pair ((t.payTab (.num 0) fixed_slot v h w₁).pair
    ((t.payTab (.num 0) fixed_pos v h w₁).pair
     ((n.payTab (.bit false) head.fst.snd.snd v h w₂).pair
      ((n.payTab (.bit false) head.snd.snd.snd.fst v h w₂).pair
       (t.payTab (.lit 0) (start.branch (.lit 1) (.lit 0)) v h w₁)))))

end

end Deck

end NR53.Recovery
