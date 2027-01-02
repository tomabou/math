import NR53.WideLabEvent
import NR53.ArchiveVolume
import NR53.ArchivePublish

/-! First pass over the event transcript. Each owner receives at most one push time per event. Duplicate mentions reserve separate scalar corrections but never duplicate a group push. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive.Wide
open Finset Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
variable {i j k l n t σ : ℕ} {G G₀ Z : Mem (Pile F)}
variable {u m h : ℕ} {q : Times} {z : Mem (Data F)} {g g₀ g' : Pile F}
  {p : Path F} {a : Rows F}
variable {A : Mem (Event F)} {e : Event F}

abbrev Survey (F : Type) := (ℕ × Mem Times) × Deltas F × Mem (Data F)

def mark (e : Event F) (k : ℕ) : Bool × ℕ :=
  let u := e.2.2 k
  (if u.1 then
     if e.1.2.2.1 u.2.1 = u.2.2.1 then
       if u.2.2.2.1 = 0 then false else true
     else true
   else false,u.2.2.1)

def pushes (e : Event F) (p : ℕ) := Named (mark e) e.2.1 p

def dot (e : Event F) (k : ℕ) : ℕ × F × F :=
  (0,(e.2.2 k).2.2.2.1,(e.2.2 k).2.2.2.1)

def beginSurvey (F : Type) [Field F] : Survey F :=
  ((0,fun _ => start),empty F,fun _ => unused F)

def recordEvent (s : Survey F) (σ : ℕ) (e : Event F) : Survey F :=
  ((s.1.1 + e.1.1,paint s.1.2 (fun i => snoc (s.1.2 i) (s.1.1,σ)) (mark e) e.2.1),
    copyInto s.2.1 (dot e) e.2.1,store s.2.2 σ e.1.2)

def survey (A : Mem (Event F)) := scan (beginSurvey F) (fun σ s => recordEvent s σ (A σ))

open scoped Classical in
theorem next_clock (A : Mem (Event F)) (σ p : ℕ) :
    (survey A (σ+1)).1.2 p =
      if pushes (A σ) p then snoc ((survey A σ).1.2 p) ((survey A σ).1.1,σ)
      else (survey A σ).1.2 p :=
  paint_value (survey A σ).1.2 (fun i => snoc ((survey A σ).1.2 i) ((survey A σ).1.1,σ))
    (mark (A σ)) (A σ).2.1 p

theorem gains_time (A : Mem (Event F)) (σ : ℕ) :
    (survey A (σ+1)).1.1 = (survey A σ).1.1 + (A σ).1.1 := rfl

theorem next_dots (A : Mem (Event F)) (σ : ℕ) :
    let a := (survey A σ).2.1
    let b := (survey A (σ+1)).2.1
    b.1 = a.1+(A σ).2.1 ∧ before a b ∧
      Sees (a.1,(A σ).2.1) b ((A σ).2.1,dot (A σ)) :=
  copied _ _ _

theorem clock_prefix (A : Mem (Event F)) (h : σ ≤ m) (p : ℕ) :
    before ((survey A σ).1.2 p) ((survey A m).1.2 p) := by
  induction m,h using Nat.le_induction with
  | base => exact before.refl _
  | succ m _ ih =>
    rw [next_clock]
    split
    · exact ih.trans ⟨Nat.le_succ _,fun _ r => snoc_prior _ r⟩
    exact ih

theorem delta_prefix (A : Mem (Event F)) (h : σ ≤ m) :
    before (survey A σ).2.1 (survey A m).2.1 := by
  induction m,h using Nat.le_induction with
  | base => exact before.refl _
  | succ m _ ih => exact ih.trans (next_dots A m).2.1

theorem handle_at (A : Mem (Event F)) (h : σ < m) :
    (survey A m).2.2 σ = (A σ).1.2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    change store (survey A m).2.2 m (A m).1.2 σ = _
    by_cases e : σ = m
    · subst m;exact store_same ..
    exact (store_other _ _ e).trans (ih (by omega))

theorem on_time (A : Mem (Event F)) (m p k : ℕ) (h : k < ((survey A m).1.2 p).1) :
    (((survey A m).1.2 p).2 k).2 < m := by
  induction m with
  | zero => exact (Nat.not_lt_zero k h).elim
  | succ m ih =>
    rw [next_clock] at h ⊢
    by_cases v : pushes (A m) p
    · rw [ite_eq_left v] at h ⊢
      change k < ((survey A m).1.2 p).1+1 at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with a|a
      · rw [snoc_prior _ a];exact Nat.lt_succ_of_lt (ih a)
      rw [a,snoc_get];exact Nat.lt_succ_self _
    rw [ite_eq_right v] at h ⊢
    exact Nat.lt_succ_of_lt (ih h)

theorem survey_space (A : Mem (Event F)) (m n : ℕ) :
    volume n (survey A m).1.2 ≤ (survey A m).2.1.1 ∧
      (survey A m).2.1.1 + m = recordCost A m := by
  induction m with
  | zero => simp [survey,scan,beginSurvey,volume,start,nil,empty,recordCost]
  | succ m ih =>
    have y := paint_bound n (A m).2.1 (survey A m).1.2
      (fun i => snoc ((survey A m).1.2 i) ((survey A m).1.1,m)) (mark (A m))
      (fun _ => le_rfl)
    rw [(next_dots A m).1]
    refine ⟨y.trans (Nat.add_le_add_right ih.1 _),?_⟩
    have W := ih.2
    unfold recordCost at W ⊢
    rw [sum_range_succ,← W,costOf]
    omega

end NR53.Front.Archive.Wide
