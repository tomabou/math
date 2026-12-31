import NR53.ReduceCode

/-! The input of the lower call, and combining the two reduced halves. -/
set_option autoImplicit false
namespace NR53.Elim
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s : ℝ}

theorem paid_bottom (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 ≤ s)
    (n w t : I → ℕ) (X : I → Grid F) (A : I → Table F)
    (hn : ∀ i, 0 < n i) (ht : ∀ i, n i ≤ t i) :
    Paid F (fun i => (((n i,w i,t i),X i),A i))
      (fun i => ((n i,w i,t i),
        reduce (n i) (w i) (t i) (lower (n i) (t i) (X i)) (A i)))
      (fun i => wideTime s (n i) (t i)) := by
  let T := fun i => wideTime s (n i) (t i)
  let a := fun i => ((n i,w i,t i),X i)
  have z := Fixed.var (F := F) (X := Args F)
  have r := Fixed.var (F := F) (X := (Args F × ℕ) × ℕ)
  have u := r.fst.fst
  have low := Fixed.payRect z.fst.fst z.fst.snd.snd
    ((u.snd.get (u.fst.fst.inc r.fst.snd)).get r.snd) a
    (wide_budget hn ht hs) (fun i => wide_box (hn i) (ht i) hs)
  have src := Paid.input (F := F) (a := fun i => (a i,A i)) (T := T)
  have arg := (src.fst.fst.pair (src.fst.seq low)).pair src.snd
  exact src.fst.fst.pair (arg.seq (paid_reduce P hs n w t _ A hn ht))

abbrev Halves (F : Type) := (Dims × Table F) × Table F

theorem paid_stack (n w t : I → ℕ) (A B : I → Table F)
    (hn : ∀ i, 0 < n i) (ht : ∀ i, n i+n i ≤ t i) (hs : 2 ≤ s) :
    Paid F (fun i => (((n i,w i,t i),A i),B i))
      (fun i => stack (n i) (t i) (A i) (B i))
      (fun i => wideTime s (n i+n i) (t i)) := by
  let a := fun i => (((n i,w i,t i),A i),B i)
  have pos : ∀ i, 0 < n i+n i := fun i => Nat.add_pos_left (hn i) _
  have h := wide_budget pos ht hs
  have z := Fixed.var (F := F) (X := Halves F)
  have l := z.fst.fst.fst
  have len := l.inc l
  have r := Fixed.var (F := F) (X := Halves F × ℕ)
  have k := r.fst.fst.fst.fst
  have pick := Fixed.by_test (r.snd.lt k) (r.fst.fst.snd.fst.get r.snd)
    (r.fst.snd.fst.get (r.snd.dec k))
  have cols := Fixed.payTab len (.num 0) pick a h
    (fun i => (wide_box (pos i) (ht i) hs).1)
  have v := Fixed.var (F := F) (X := (Halves F × ℕ) × ℕ)
  have y := v.fst.fst
  have i := v.fst.snd
  have k' := y.fst.fst.fst
  have cell := Fixed.by_test (i.lt k') ((y.fst.snd.snd.get i).get v.snd)
    ((y.snd.snd.get (i.dec k')).get v.snd)
  have grid := Fixed.payRect len z.fst.fst.snd.snd cell a h
    (fun j => wide_box (pos j) (ht j) hs)
  exact cols.pair grid

theorem paid_unite (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 ≤ s)
    (n w t : I → ℕ) (A B : I → Table F)
    (hn : ∀ i, 0 < n i) (ht : ∀ i, n i + n i ≤ t i) :
    Paid F (fun i => (((n i,w i,t i),A i),B i))
      (fun i => unite (n i) (w i) (t i) (A i) (B i))
      (fun i => wideTime s (n i+n i) (t i)) := by
  let T := fun i => wideTime s (n i+n i) (t i)
  let a := fun i => (((n i,w i,t i),A i),B i)
  have le := fun i => Nat.le_trans (Nat.le_add_right (n i) (n i)) (ht i)
  have red := (paid_reduce P hs n w t (fun i => (A i).2) B hn le).mono (U := T)
    (fun i => wide_mono (Nat.le_add_right _ _) hs)
  have src := Paid.input (F := F) (a := a) (T := T)
  have grid := ((src.fst.fst.pair src.fst.snd.snd).pair src.snd).seq red
  have prep := (src.fst.fst.pair (src.fst.snd.fst.pair grid)).pair src.snd
  exact prep.seq (paid_stack n w t _ B hn ht hs)

end NR53.Elim
