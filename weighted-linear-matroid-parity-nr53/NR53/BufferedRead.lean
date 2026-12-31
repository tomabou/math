import NR53.Buffered
import NR53.Argmax

/-! A random access into the pending panel takes linear time
in its current inner dimension. Full rows and columns pay per access. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Buffered
open Finset
variable {F : Type} [Field F] {r w a b x y i j : ℕ}
variable [DecidableEq F] {I : Type*} {X : Type} {T : I → ℝ} {s : ℝ}

theorem fixed_fresh {A : X → Grid F} (v : Fixed F A) :
    Fixed F (fun i => fresh (A i)) :=
  (Fixed.num 0).pair (v.pair (((Fixed.lit 0).empty.empty).pair (Fixed.lit 0).empty.empty))

theorem fixed_append {m : X → Panel F} {u v : X → Mem F} (z : Fixed F m)
    (a : Fixed F u) (b : Fixed F v) : Fixed F (fun i => append (m i) (u i) (v i)) :=
  (z.fst.inc (.num 1)).pair (z.snd.fst.pair
    ((z.snd.snd.fst.put z.fst a).pair (z.snd.snd.snd.put z.fst b)))

omit [DecidableEq F] in
theorem entry_scan (m : Panel F) (i j n : ℕ) :
    scan (m.2.1 i j) (fun k v => v - m.2.2.1 k i * m.2.2.2 k j) n =
      m.2.1 i j - ∑ k : Fin n, m.2.2.1 k.val i * m.2.2.2 k.val j := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,ih,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,sub_add_eq_sub_sub]

theorem paid_at (m : I → Panel F) (i j : I → ℕ) (h : Budget T)
    (le : ∀ t, ((m t).1:ℝ) ≤ T t) :
    Paid F (fun t => (m t,i t,j t)) (fun t => atEntry (m t) (i t) (j t)) T := by
  let A := Panel F × ℕ × ℕ
  have v := Fixed.var (F := F) (X := A)
  have w := Fixed.var (F := F) (X := (A × ℕ) × F)
  have d := w.fst.fst.fst.snd.snd
  have x := (d.fst.get w.fst.snd).get w.fst.fst.snd.fst
  have y := (d.snd.get w.fst.snd).get w.fst.fst.snd.snd
  exact (v.fst.fst.payScan ((v.fst.snd.fst.get v.snd.fst).get v.snd.snd)
    (w.snd.sub (x.mul y)) (fun t => (m t,i t,j t)) h le).congr
    (fun t => entry_scan (m t) (i t) (j t) _)

theorem read_entry {a : I → X} {m : I → Panel F} {i j : I → ℕ} (v : Paid F a m T)
    (u : Paid F a i T) (w : Paid F a j T) (h : Budget T) (le : ∀ t, ((m t).1:ℝ) ≤ T t) :
    Paid F a (fun t => atEntry (m t) (i t) (j t)) T :=
  (v.pair (u.pair w)).seq (paid_at m i j h le)

theorem paid_row (m : I → Panel F) (n i : I → ℕ) (h : Budget T)
    (le : ∀ t, (n t:ℝ)*((m t).1+1:ℝ) ≤ T t) :
    Paid F (fun t => (m t,n t,i t)) (fun t => rowAt (m t) (n t) (i t)) T := by
  let a := fun t => (m t,n t,i t)
  let U := fun t => ((m t).1+1:ℝ)
  have u : Budget U := by intro t; unfold U; simp
  apply Paid.tabulate (f := fun t => atEntry (m t) (i t)) (n := n)
    h u 1 (by simpa using le) Paid.input.snd.fst ((Fixed.lit 0).paid a h)
  have z := Paid.input (F := F) (a := fun k : Tick n => (a k.1,k.2.val))
    (T := fun k => U k.1)
  exact read_entry z.fst.fst z.fst.snd.snd z.snd (fun k => u k.1)
    (fun _ => le_add_of_nonneg_right zero_le_one)

theorem paid_col (m : I → Panel F) (n j : I → ℕ) (h : Budget T)
    (le : ∀ t, (n t:ℝ)*((m t).1+1:ℝ) ≤ T t) :
    Paid F (fun t => (m t,n t,j t)) (fun t => colAt (m t) (n t) (j t)) T := by
  let a := fun t => (m t,n t,j t)
  let U := fun t => ((m t).1+1:ℝ)
  have u : Budget U := by intro t; unfold U; simp
  apply Paid.tabulate (f := fun t k => atEntry (m t) k (j t)) (n := n)
    h u 1 (by simpa using le) Paid.input.snd.fst ((Fixed.lit 0).paid a h)
  have z := Paid.input (F := F) (a := fun k : Tick n => (a k.1,k.2.val))
    (T := fun k => U k.1)
  exact read_entry z.fst.fst z.snd z.fst.snd.snd (fun k => u k.1)
    (fun _ => le_add_of_nonneg_right zero_le_one)

end NR53.Buffered
