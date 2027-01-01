import FastLDMI.Audit.Field.Terms
import FastLDMI.Window.Tiles.Row

/-! # Initial contents on unbounded domains

Tile addresses are bounded by the counter returned by integer division.
A shield bit is consumed at a label index. The pointwise theorems below
cover every such access, with no initialization of irrelevant cells. -/
namespace FastLDMI.Arms.TJ.Shield.Zero
open Dag
noncomputable section

variable {I K : Type} [LinearOrder I] [Field K] [DecidableEq K]

def scratch (old : ℕ → Bool) (r : List (Label I K)) :
    List (Label I K) → ℕ → Measured (ℕ → Bool)
  | [],_ => ⟨old,steps [.read,.jump,.write]⟩
  | w::l,i =>
    let y := scratch old r l (i+1)
    let k := search w.2.f r
    ⟨Function.update y.result i (!k.result),y.time+k.time+
      steps [.read,.jump,.read,.add,.jump,.read,.read,.read,.jump,.read,.read,.write]⟩

theorem scratch_ok (old : ℕ → Bool) (r l : List (Label I K)) (i : ℕ) :
    let a := scratch old r l i
    let b := omitAt r l i
    a.time = b.time ∧ ∀ j, i ≤ j → j < i+l.length → a.result j = b.result j := by
  induction l generalizing i with
  | nil => exact ⟨rfl,fun j lo hi => (Nat.not_lt.mpr lo hi).elim⟩
  | cons w l h =>
    obtain ⟨c,m⟩ := h (i+1)
    simp only [scratch,omitAt,search_eq,c,true_and,List.length_cons]
    intro j a b
    by_cases v : j = i
    · subst j; simp
    rw [Function.update_of_ne v,Function.update_of_ne v]
    exact m _ (by omega) (by omega)

theorem mark_label (old : ℕ → Bool) (r l : List (Label I K)) :
    let a := scratch old r l 0
    let b := omitAt r l 0
    a.time = b.time ∧ ∀ j : Fin l.length, a.result j.val = b.result j.val :=
  let h := scratch_ok old r l 0
  ⟨h.1,fun j => h.2 _ (Nat.zero_le _) (by simp)⟩

end
end FastLDMI.Arms.TJ.Shield.Zero

namespace FastLDMI.Gliding.Tiles
open LDMI MM Arms.Dag
open Polar Arbor Motion Conform Canopy Patch Transit
open Distance Numeric Numeric.Dispatch Ferry Recode Cells
noncomputable section

variable {V K : Type} [Field K] {k n : ℕ}
  (old : Buffer k K) (b : Axis (Fin k)) (e : Fin k → V) (a : V ≃ Fin n)
  (B : Matrix V V K) (c : Session.Capsule (Fin k) K)

def paint : ℕ → Result (Buffer k K)
  | 0 => ⟨old,steps [.read,.jump,.write]⟩
  | d+1 =>
    let p := paint d
    let q := castBlock b e a B c d
    ⟨Function.update p.value d (some q.value),p.cost+q.cost+steps [
      .read,.jump,.read,.add,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.write,.write,.write,.write,.write,.write]⟩

theorem paint_ok (d : ℕ) :
    let p := paint old b e a B c d
    let q := fill b e a B c d
    p.cost = q.cost ∧ ∀ r < d, p.value r = q.value r := by
  induction d with
  | zero => exact ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ d ih =>
    simp only [paint,fill,ih.1,true_and]
    intro r h
    cases Nat.lt_succ_iff_lt_or_eq.mp h with
    | inl t =>
      rw [Function.update_of_ne t.ne,Function.update_of_ne t.ne]
      exact ih.2 r t
    | inr t => subst r; simp

theorem read_painted (h : 0 < k) :
    let p := paint old b e a B c (n/k+1)
    let q := fill b e a B c (n/k+1)
    p.cost = q.cost ∧ ∀ i j, read a h p.value i j = read a h q.value i j := by
  obtain ⟨w,t⟩ := paint_ok old b e a B c (n/k+1)
  refine ⟨w,?_⟩
  intro i j
  have v := Nat.lt_succ_of_le (Nat.div_le_div_right (c:=k) (a i).isLt.le)
  simp only [read,t _ v]

end
end FastLDMI.Gliding.Tiles
