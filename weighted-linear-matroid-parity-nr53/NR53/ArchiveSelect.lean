import NR53.Argmax
import NR53.SparseUpdateNames

/-! Write a value determined by the original snapshot at a selected address. Duplicate addresses have exactly the same effect as a single write. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable [DecidableEq F]

section

def paint (x y : Mem Y) (g : ℕ → Bool × ℕ) :=
  scan x fun i c => if (g i).1 then store c (g i).2 (y (g i).2) else c

def Named (g : ℕ → Bool × ℕ) (k j : ℕ) :=
  ∃ i < k, (g i).1 = true ∧ (g i).2 = j

open scoped Classical in
theorem paint_value (x y : Mem Y) (g : ℕ → Bool × ℕ) (k j : ℕ) :
    paint x y g k j = if Named g k j then y j else x j := by
  induction k with
  | zero => simp [paint,scan,Named]
  | succ k ih =>
    have h : Named g (k+1) j ↔ Named g k j ∨ (g k).1 = true ∧ (g k).2 = j := by
      unfold Named
      rw [Nat.exists_lt_succ_right]
    change (if (g k).1 then store (paint x y g k) (g k).2 (y (g k).2) else
      paint x y g k) j = _
    by_cases a : (g k).1 = true
    · by_cases b : (g k).2 = j
      · simp [a,b,h,store]
      simp [a,b,h,store,ih,Ne.symm b]
    simp [a,h,ih]

theorem pay_paint {x : X → Mem Y} {g : X → ℕ → Bool × ℕ} {y : X → Mem Y} {m : X → ℕ}
    (u : Fixed F x) (v : Fixed F (fun j : X × ℕ => y j.1 j.2))
    (w : Fixed F (fun j : X × ℕ => g j.1 j.2)) (z : Fixed F m)
    (a : I → X) (b : Budget T) (r : ∀ i, (m (a i):ℝ) ≤ T i) :
    Paid F a (fun i => paint (x (a i)) (y (a i)) (g (a i)) (m (a i))) T := by
  have q := Fixed.var (F:=F) (X:=(X × ℕ) × Mem Y)
  have l := q.fst.seq w
  have t := (q.fst.fst.pair l.snd).seq v
  exact z.payScan u (l.fst.branch (q.snd.put l.snd t) q.snd) a b r

end

end NR53.Front.Archive
