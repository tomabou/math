import NR53.DuelPrice
import NR53.DuelResult
import NR53.BranchesPaid

/-! The comparator only runs on a still unmarked live direction.
Labels and the two precomputed indices travel through the loop explicitly. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Buffered.Duel
open Finset UMP.Root
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {X : Type} {T : I → ℝ}

theorem fixed_need {d : X → Test F} {j : X → ℕ} {s : X → Temp}
    (v : Fixed F d) (u : Fixed F s) (y : Fixed F j) :
    Fixed F (fun t => need (d t) (s t) (j t)) :=
  (u.snd.fst.neg.both (fixed_live v y)).both (u.fst.get (v.snd.fst.snd.get y)).neg

theorem fixed_judge {d : X → Test F} {j y : X → ℕ} {s : X → Temp}
    (v : Fixed F d) (u : Fixed F s) (p : Fixed F j) (q : Fixed F y) :
    Fixed F (fun t => judge (d t) (s t) (j t) (y t)) :=
  .by_test (q.lt v.fst.fst.fst) (u.fst.pair ((Fixed.bit true).pair (p.pair q)))
    ((u.fst.put (v.snd.fst.snd.get p) (.bit true)).pair
      ((Fixed.bit false).pair ((Fixed.num 0).pair (.num 0))))

theorem paid_attempt (d : I → Test F) (s : I → Temp) (j : I → ℕ)
    (h : ∀ i, Open (d i)) :
    Paid F (fun i => (d i,alpha (d i),s i,j i)) (fun i => attempt (d i) (s i) (j i))
      (fun i => bill (d i) (s i) (j i)) := by
  let A := Test F × ℕ × Temp × ℕ
  let x : I → A := fun i => (d i,alpha (d i),s i,j i)
  let v := fun i => need (d i) (s i) (j i)
  let U := fun i => bill (d i) (s i) (j i)
  have u : Budget U := fun _ => bill_pos _ _ _
  have a := Fixed.var (F := F) (X := A)
  have w : Paid F x v U := (fixed_need a.fst a.snd.snd.fst a.snd.snd.snd).paid _ u
  apply Paid.split u w
  · let J := {i // v i = true}
    have l : Budget (fun i : J => U i) := fun _ => u _
    have g (i : J) : (height (d i):ℝ) * ((data (d i)).1+1:ℝ) ≤ U i := by
      unfold U
      rw [bill,ite_eq_left i.property]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    have z := Paid.input (F := F) (a := fun i : J => x i) (T := fun i => U i)
    have y := (z.fst.pair (z.snd.fst.pair z.snd.snd.snd)).seq
      (paid_second (fun i : J => d i) (fun i => j i) (fun i => (h i).first.2.1) l g)
    have p := Fixed.var (F := F) (X := A × ℕ)
    apply ((z.pair y).thenFixed
      (fixed_judge p.fst.fst p.fst.snd.snd.fst p.fst.snd.snd.snd p.snd) l).congr
    intro i;rw [attempt,ite_eq_left i.property];rfl
  · let J := {i // v i ≠ true}
    apply (a.snd.snd.fst.paid (fun i : J => x i) (fun i => u i)).congr
    intro i;rw [attempt,ite_eq_right i.property]

theorem paid_trials (d : I → Test F) (g : ∀ i, Open (d i)) (h : Budget T)
    (l : ∀ i, spent (d i) (width (d i)+1) ≤ T i) :
    Paid F (fun i => (d i,alpha (d i),gamma (d i)))
      (fun i => trials (d i) (width (d i)+1)) T := by
  let A := Test F × ℕ × ℕ
  let x : I → A := fun i => (d i,alpha (d i),gamma (d i))
  let n := fun i => width (d i)+1
  let U := fun i k => bill (d i) (trials (d i) k) (slot (d i) k)
  have z := Fixed.var (F := F) (X := A)
  apply Paid.amortized (n := n) (s := fun i => trials (d i)) (U := U) h
    (fun _ _ _ => bill_pos _ _ _) 1 (fun i => by rw [Nat.cast_one,one_mul];exact l i)
    ((z.fst.fst.fst.snd.inc (.num 1)).paid x h)
    (((Fixed.bit false).empty.pair ((Fixed.bit false).pair
      ((Fixed.num 0).pair (Fixed.num 0)))).paid x h)
  have w := Fixed.var (F := F) (X := (A × ℕ) × Temp)
  have i := w.fst.snd
  have a := w.fst.fst
  have j := Fixed.by_test (i.eq (.num 0)) a.snd.snd (i.dec (.num 1))
  let b := fun t : Tick n => ((x t.1,t.2.val),trials (d t.1) t.2.val)
  have l : Budget (fun t : Tick n => U t.1 t.2.val) := fun t => bill_pos _ _ _
  exact ((a.fst.pair (a.snd.fst.pair (w.snd.pair j))).paid b l).seq
    (paid_attempt (fun t : Tick n => d t.1) (fun t => trials (d t.1) t.2.val)
      (fun t => slot (d t.1) t.2.val) (fun t => g t.1))

/-! One deterministic executable test, with all lookups and relabelling
included in the amortized bill. -/
theorem paid_decide (d : I → Test F) (s : I → Temp) (h : Budget T)
    (le : ∀ i, (width (d i):ℝ) ≤ T i) :
    Paid F (fun i => ((d i,alpha (d i),gamma (d i)),s i))
      (fun i => decideAt (d i) (s i)) T := by
  let A := (Test F × ℕ × ℕ) × Temp
  let x : I → A := fun i => ((d i,alpha (d i),gamma (d i)),s i)
  have z := Fixed.var (F := F) (X := A)
  have w := Fixed.var (F := F) (X := A × ℕ)
  have v := w.fst.fst.fst.snd.fst.snd
  have p := z.fst.fst.fst.fst.snd.payTab (.num 0)
    ((w.fst.snd.fst.get (v.get w.snd)).branch (v.get w.fst.fst.snd.fst) (v.get w.snd)) x h le
  have l := z.snd.snd.snd
  have g := (fixed_diff z.fst.fst z.fst.snd.fst l.fst).branch z.fst.snd.fst z.fst.snd.snd
  have a := z.fst.fst.snd.fst.fst.get z.fst.snd.fst
  exact p.pair ((z.snd.snd.fst.pair ((g.pair l.fst).pair (a.pair l.snd))).paid x h)

theorem paid (d : I → Test F) :
    Paid F d (fun i => result (d i)) (fun i => total (d i)) := by
  let T := fun i => total (d i)
  have h : Budget T := fun _ => le_trans (by simp) (total_le _)
  have l : ∀ i, (width (d i):ℝ) ≤ T i :=
    fun i => (le_add_of_nonneg_right zero_le_one).trans (total_le _)
  have a := paid_choices d h l
  have z := Paid.input (F := F) (a := d) (T := T)
  have q := (a.snd.pair z.fst.fst.snd).thenFixed (Fixed.left.lt Fixed.right) h
  apply Paid.test (p := fun i => gamma (d i) < width (d i)) h q
  · let J := {i // gamma (d i) < width (d i)}
    have y := (z.pair a).pull (fun i : J => i.val)
    have w := y.seq (paid_trials (fun i : J => d i) (fun i => opened i.property)
      (fun i => h i) (by
        intro i
        unfold T total
        rw [ite_eq_left i.property]
        exact le_add_of_nonneg_left (by positivity)))
    apply ((y.pair w).seq (paid_decide _ _ (fun i => h i) (fun i => l i))).congr
    intro i;rw [result,ite_eq_left i.property]
  · let J := {i // ¬ gamma (d i) < width (d i)}
    have w := Fixed.var (F := F) (X := Test F)
    have u := (Fixed.num (F := F) (X := Test F) 0).pair (.num 0)
    apply ((w.snd.fst.snd.pair ((Fixed.bit false).pair (u.pair u))).paid
      (fun i : J => d i) (fun i => h i)).congr
    intro i;rw [result,ite_eq_right i.property];rfl

end NR53.Buffered.Duel
