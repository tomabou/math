import FastLDMI.Arms.Dag.Evaluate

/-! # Charged recovery, scanning the scalar inputs to each marked path -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {M : I → Symbol I K} {s t w : Finset I} {m : List (Mark I K)}
    {x : Symbol I K} {o : Order I} {n a b : ℕ}

inductive ExecClimb (o : Order I) (M : I → Symbol I K) (s : Finset I) :
    Symbol I K → Finset I → ℕ → Prop
  | stop {x} : o.last s ((x : Symbol I K).atRow 0) (x.atRow 0) = none →
      ExecClimb o M s x ∅ (bill o [.read,.seek s x x,.jump,.empty,.write])
  | step {x i t n} : o.last s ((x : Symbol I K).atRow 0) (x.atRow 0) = some i →
      ExecClimb o M s (M i) t n →
      ExecClimb o M s x (insert i t)
        (bill o [.read,.seek s x x,.jump,.read,.jump,.insert t i,.write]+n)

theorem Climb.run (p : Climb (view M 0) s (x.atRow 0) t) (o : Order I) :
    ∃ n, ExecClimb o M s x t n := by
  suffices ∀ y t, Climb (view M 0) s y t → ∀ z : Symbol I K, y = z.atRow 0 →
      ∃ n, ExecClimb o M s z t n from this _ _ p _ rfl
  intro y t v
  induction v with
  | stop h =>
    rintro z rfl; exact ⟨_,.stop ((o.quiet _ _).mpr h)⟩
  | @step y i _ h _ ih =>
    rintro z rfl
    obtain ⟨_,d⟩ := ih (M i) rfl
    exact ⟨_,.step ((o.high _ _ _).mpr h) d⟩

theorem local_le (o : Order I) (ops : List (Op I K)) (b : ops.length ≤ 240) :
    bill o ops ≤ fee o := (bill_bound _ _).trans (Nat.mul_le_mul_left _ b)

theorem ExecClimb.spec (p : ExecClimb o M s x t n) (h : Ordered (view M 0)) :
    Climb (view M 0) s (x.atRow 0) t ∧ n ≤ fee o * (t.card+1) := by
  induction p with
  | stop e =>
    refine ⟨.stop ((o.quiet _ _).mp e),?_⟩
    rw [card_empty,zero_add,mul_one];exact local_le _ _ (by simp)
  | step e _ ih =>
    refine ⟨.step ((o.high _ _ _).mp e) ih.1,?_⟩
    rw [card_insert_of_notMem ((ih.1.track h).top (h.low _)).out,Nat.mul_succ]
    exact (Nat.add_le_add (local_le _ _ (by simp)) ih.2).trans_eq (Nat.add_comm _ _)

inductive ExecReplay (o : Order I) (M : I → Symbol I K) :
    List (Mark I K) → Finset I → ℕ → Finset I → ℕ → ℕ → Prop
  | nil {t a} : ExecReplay o M [] t a t a (bill (K := K) o [.read,.jump,.write])
  | add {m t a w b i n} : ExecReplay o M m (insert i t) (a+1) w b n →
      ExecReplay o M (.add i :: m) t a w b
        (bill (K := K) o [.read,.jump,.read,.read,.jump,.insert t i,.jump]+n)
  | climb {m t a w b s u x n q} : ExecClimb o M s x u n →
      ExecReplay o M m (t ∪ u) (a+u.card) w b q →
      ExecReplay o M (.climb s x :: m) t a w b
        (bill (K := K) o [.read,.jump,.read,.read,.read,.jump,.unite t u,.jump]+n+q)

theorem Replay.run (r : Replay M m t a w b) (o : Order I) :
    ∃ n, ExecReplay o M m t a w b n := by
  induction r with
  | nil => exact ⟨_,.nil⟩
  | add _ ih =>
    obtain ⟨_,v⟩ := ih
    exact ⟨_,.add v⟩
  | climb h _ ih =>
    obtain ⟨_,p⟩ := h.run o
    obtain ⟨_,v⟩ := ih
    exact ⟨_,.climb p v⟩

theorem ExecReplay.spec (v : ExecReplay o M m t a w b n) (h : Ordered (view M 0)) :
    Replay M m t a w b ∧ n + fee o * a ≤ fee o * (2*m.length+1+b) := by
  induction v with
  | nil =>
    refine ⟨.nil,?_⟩
    simp only [List.length_nil,mul_zero,zero_add,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (local_le _ _ (by simp)) _
  | add _ ih =>
    refine ⟨.add ih.1,?_⟩
    refine (Nat.add_le_add_right (Nat.add_le_add_right (local_le _ _ (by simp)) _) _).trans ?_
    have m := ih.2
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (fee o) 2] at m ⊢
    omega
  | climb r _ ih =>
    obtain ⟨p,q⟩ := r.spec h
    refine ⟨.climb p ih.1,?_⟩
    refine (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (local_le _ _ (by simp)) q) _) _).trans ?_
    have m := ih.2
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (fee o) 2] at m ⊢
    omega

end FastLDMI.Arms.Dag
