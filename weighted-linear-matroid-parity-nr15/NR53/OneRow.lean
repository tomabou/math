import NR53.ReduceCode

/-! Terminal search for a nonzero scalar, and normalization of a single row. -/
set_option autoImplicit false
namespace NR53.Elim
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s : ℝ}

theorem paid_find (w : I → ℕ) (a : I → Mem F) {T : I → ℝ}
    (h : Budget T) (le : ∀ i, (w i : ℝ) ≤ T i) :
    Paid F (fun i => (w i,a i)) (fun i => find (w i) (a i)) T := by
  let st := fun i => scan (w i) (fun j k => if a i j = 0 then k else j)
  have z := Paid.input (F := F) (a := fun i => (w i,a i)) (T := T)
  apply Paid.loop (s := st) h (U := fun _ => 1) (fun _ => le_rfl)
    1 (by simpa using le) z.fst z.fst
  have u := Fixed.var (F := F) (X := ((ℕ × Mem F) × ℕ) × ℕ)
  have f := Fixed.by_test ((u.fst.fst.snd.get u.fst.snd).isZero) u.snd u.fst.snd
  exact f.paid _ (fun _ => le_rfl)

theorem paid_leaf (w t : I → ℕ) (X : I → Grid F)
    (ht : ∀ i, 0 < t i) (hw : ∀ i, w i ≤ t i) (hs : 2 ≤ s) :
    Paid F (fun i => (((1:ℕ),w i,t i),X i)) (fun i => oneRow (w i) (t i) (X i))
      (fun i => wideTime s 1 (t i)) := by
  let a := fun i => (((1:ℕ),w i,t i),X i)
  let T := fun i => wideTime s 1 (t i)
  have h : Budget T := wide_budget (n := fun _ => 1) (fun _ => by decide) ht hs
  have z := Fixed.var (F := F) (X := Args F)
  have row := z.snd.get (.num 0)
  have k := ((z.fst.snd.fst.pair row).paid a h).seq
    (paid_find w (fun i => X i 0) h (fun i =>
      (Nat.cast_le.mpr (hw i)).trans (wide_box (by decide : 0 < 1) (ht i) hs).2.1))
  have r := Fixed.var (F := F) (X := Args F × ℕ)
  have u := Fixed.var (F := F) (X := ((Args F × ℕ) × ℕ) × ℕ)
  have y := u.fst.fst
  have v := y.fst.snd.get (.num 0)
  have cell := Fixed.by_test (y.snd.lt y.fst.fst.snd.fst)
    ((v.get u.snd).div (v.get y.snd)) (v.get u.snd)
  have copy := Fixed.payRect (.num 1) r.fst.fst.snd.snd cell
    (fun i => (a i,find (w i) (X i 0))) h
    (fun i => wide_box (by decide : 0 < 1) (ht i) hs)
  exact (k.thenFixed Fixed.var.empty h).pair ((Paid.input.pair k).seq copy)

end NR53.Elim
