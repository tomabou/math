import FastLDMI.Blocking.Cardinality

/-! Uniform tasks for a caller with a fixed real table.
The time is the actual cost field of the execution on this input.
The unit-cap variant deliberately ends before performing a pivot. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Fixed
open LDMI HI Finset MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]
    {M : LDMI.Mat (Axes T I) K} {live t u : Finset T} {s q : Finset I}
    {tt : Axis T} {ii : Axis I} {z : Schedule T I (HI.Code.Bank I)}
    {g : Kernels} {ε X Y C D : ℝ} {cap n : ℕ}


open Scaling

def task (g : Kernels) (tt : Axis T) (ii : Axis I) :
    Scaling.Task (LDMI.Mat (Axes T I) K × Finset T × ℕ) (Answer T I) :=
  fun x y t => solve g tt ii x.1 x.2.1 x.2.2 = ⟨y,t⟩

theorem deterministic (g : Kernels) (tt : Axis T) (ii : Axis I) :
    Task.Deterministic (task (K:=K) g tt ii) :=
  fun h k => Result.mk.inj (h.symm.trans k)

theorem total (g : Kernels) (tt : Axis T) (ii : Axis I)
    (x : LDMI.Mat (Axes T I) K × Finset T × ℕ) :
    ∃ y t, task g tt ii x y t :=
  ⟨_,_,rfl⟩

theorem run (h : Realizes g ε X Y C D) (tt : Axis T) (ii : Axis I)
    (hM : Alt M) (live : Finset T) (cap : ℕ) {E : ℝ}
    (hE : ∀ n : ℕ, 0 < n → ((levels n:ℝ)+1) ≤ E * (n:ℝ)^ε) :
    ∃ t s k time, task g tt ii (M,live,cap) (t,s,k) time ∧ Done M live cap (t,s,k) ∧
      (time:ℝ) ≤ finalRate Y C D E ε * (width T I:ℝ)^((5:ℝ)/2+2*ε) :=
  ⟨_,_,_,_,rfl,solve_spec h tt ii hM live cap hE⟩

structure Uniform (g : Kernels) (L ε : ℝ) : Prop where
  pos : 0 < L
  gives : ∀ {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]
    (tt : Axis T) (ii : Axis I) (M : LDMI.Mat (Axes T I) K) (live : Finset T) (cap : ℕ),
    Alt M → ∃ t s k time,
      task g tt ii (M,live,cap) (t,s,k) time ∧ Done M live cap (t,s,k) ∧
      (time:ℝ) ≤ L * (width T I:ℝ)^((5:ℝ)/2+ε)

theorem uniform_of_kernels (h : Realizes g ε X Y C D) :
    ∃ L, Uniform g L (2*ε) := by
  obtain ⟨E,hE,h'⟩ := Paired.levels_rate h.positive
  have hr := rate_pos h
  exact ⟨finalRate Y C D E ε,
    by unfold finalRate; positivity,
    fun tt ii _ live cap ha => run h tt ii ha live cap h'⟩

theorem uniform {ε : ℝ} (he : 0 < ε) : ∃ g L, Uniform g L ε := by
  obtain ⟨g,X,Y,C,D,h⟩ := matrix_kernels (show 0 < ε/2 by positivity)
  obtain ⟨L,hh⟩ := uniform_of_kernels h
  rw [show 2*(ε/2) = ε by ring] at hh
  exact ⟨g,L,hh⟩

def firstTask (g : Kernels) (tt : Axis T) (ii : Axis I) :
    Scaling.Task (LDMI.Mat (Axes T I) K × Finset T) (Option (Move T I)) :=
  fun x y t => search g tt ii x.1 x.2 1 = ⟨y,t⟩

theorem first_deterministic (g : Kernels) (tt : Axis T) (ii : Axis I) :
    Task.Deterministic (firstTask (K:=K) g tt ii) :=
  fun h k => Result.mk.inj (h.symm.trans k)

theorem first_run (h : Realizes g ε X Y C D) (tt : Axis T) (ii : Axis I)
    (hM : Alt M) (live : Finset T) :
    ∃ a time, firstTask g tt ii (M,live) a time ∧ Found M live 1 a ∧
      (time:ℝ) ≤ scanRate Y ε * base (width T I) ε := by
  obtain ⟨found,hc⟩ := search_spec tt ii h hM live Nat.one_pos
  refine ⟨_,_,rfl,found,?_⟩
  have fact : ∀ a, Found M live 1 a → factor a = 1 := by
    intro a ha
    cases ha with
    | none => rfl
    | @some a ha =>
      have e : a.p.gains = 1 := Nat.le_antisymm ha.fits ha.positive
      simp [factor,e]
  simpa only [fact _ found, Nat.cast_one,one_mul] using hc

theorem miss_empty (hM : Alt M) (miss : (plain M live).stopped)
    (ht : t ⊆ live) (hr : Reg M (axes t s)) : t = ∅ := by
  have done := (trace_nil (cap:=1) hM (fun _ => miss)).done
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
    ((done.optimal Nat.one_pos t s ht hr).trans (by simp)))

end
end FastLDMI.Blocking.Fixed
