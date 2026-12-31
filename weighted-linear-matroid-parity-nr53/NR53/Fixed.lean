import NR53.Machine
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic

/-! Closure lemmas for computations bounded by a fixed constant. A bound
may depend on a fixed finite formula, never on the operand values.
Every closure proof constructs a term of the finite language Code. -/
set_option autoImplicit false
namespace NR53

variable {X Y Z F : Type} [Field F] [DecidableEq F]

def Fixed (F : Type) [Field F] [DecidableEq F] (f : X → Y) : Prop :=
  ∃ k : ℕ, Computes F f (fun _ => k)

namespace Fixed

variable {f : X → Y} {g : X → Z}

theorem var : Fixed F (fun x : X => x) := ⟨0,Computes.var⟩
theorem left : Fixed F (fun x : X × Y => x.1) := ⟨0,Computes.left⟩
theorem right : Fixed F (fun x : X × Y => x.2) := ⟨0,Computes.right⟩

theorem congr {g : X → Y} (h : Fixed F f) (e : ∀ x, f x = g x) : Fixed F g := by
  rw [← funext e]
  exact h

theorem pair (h : Fixed F f) (i : Fixed F g) : Fixed F (fun x => (f x,g x)) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := i
  exact ⟨p+q,hp.pair hq⟩

theorem seq {j : Y → Z} (h : Fixed F f) (i : Fixed F j) :
    Fixed F (fun x => j (f x)) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := i
  exact ⟨p+q,hp.seq hq⟩

theorem fst {a : X → Y × Z} (h : Fixed F a) : Fixed F (fun x => (a x).1) :=
  h.seq left

theorem snd {a : X → Y × Z} (h : Fixed F a) : Fixed F (fun x => (a x).2) :=
  h.seq right

theorem branch {t : X → Bool} {j : X → Y} (ht : Fixed F t) (h : Fixed F f)
    (i : Fixed F j) : Fixed F (fun x => if t x then f x else j x) := by
  obtain ⟨u,hu⟩ := ht
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := i
  exact ⟨u+1+p+q,(hu.branch hp hq).mono (fun x => by split <;> omega)⟩

theorem by_test {t : X → Prop} [DecidablePred t] {j : X → Y}
    (ht : Fixed F (fun x => decide (t x))) (h : Fixed F f)
    (i : Fixed F j) : Fixed F (fun x => if t x then f x else j x) :=
  (ht.branch h i).congr (by intro x; simp)

theorem num (c : ℕ) : Fixed F (fun _ : X => c) :=
  ⟨1,.num c,fun _ => ⟨rfl,le_rfl⟩⟩

theorem int (c : ℤ) : Fixed F (fun _ : X => c) :=
  ⟨1,.int c,fun _ => ⟨rfl,le_rfl⟩⟩

theorem lit (c : F) : Fixed F (fun _ : X => c) :=
  ⟨1,.lit c,fun _ => ⟨rfl,le_rfl⟩⟩

theorem bit (c : Bool) : Fixed F (fun _ : X => c) :=
  ⟨1,.bit c,fun _ => ⟨rfl,le_rfl⟩⟩

theorem empty (h : Fixed F f) : Fixed F (fun x (_ : ℕ) => f x) :=
  h.seq (j := fun y (_ : ℕ) => y) ⟨1,.empty,fun _ => ⟨rfl,le_rfl⟩⟩

theorem isZero {a : X → F} (h : Fixed F a) :
    Fixed F (fun x => decide (a x = 0)) :=
  h.seq (j := fun y => decide (y = 0)) ⟨1,.isZero,fun _ => ⟨rfl,le_rfl⟩⟩

theorem clip {a : X → ℤ} (h : Fixed F a) : Fixed F (fun x => (a x).toNat) := by
  apply h.seq (j := fun y => y.toNat)
  refine ⟨3,.clip,fun y => ?_⟩
  simp only [Code.run]
  split <;> exact ⟨by omega,le_rfl⟩

theorem half {a : X → ℤ} (h : Fixed F a) : Fixed F (fun x => a x / 2) :=
  h.seq (j := fun y => y / 2) ⟨1,.half,fun _ => ⟨rfl,le_rfl⟩⟩

theorem add {a : X → F} {b : X → F}
    (h : Fixed F a) (i : Fixed F b) : Fixed F (fun x => a x + b x) :=
  (h.pair i).seq (j := fun y => y.1 + y.2)
    ⟨1,.add,fun _ => ⟨rfl,le_rfl⟩⟩

theorem sub {a : X → F} {b : X → F}
    (h : Fixed F a) (i : Fixed F b) : Fixed F (fun x => a x - b x) :=
  (h.pair i).seq (j := fun y => y.1 - y.2)
    ⟨1,.sub,fun _ => ⟨rfl,le_rfl⟩⟩

theorem mul {a : X → F} {b : X → F}
    (h : Fixed F a) (i : Fixed F b) : Fixed F (fun x => a x * b x) :=
  (h.pair i).seq (j := fun y => y.1 * y.2)
    ⟨1,.mul,fun _ => ⟨rfl,le_rfl⟩⟩

theorem plus {a : X → ℤ} {b : X → ℤ}
    (h : Fixed F a) (i : Fixed F b) : Fixed F (fun x => a x + b x) :=
  (h.pair i).seq (j := fun y => y.1 + y.2)
    ⟨1,.plus,fun _ => ⟨rfl,le_rfl⟩⟩

theorem minus {a : X → ℤ} {b : X → ℤ}
    (h : Fixed F a) (i : Fixed F b) : Fixed F (fun x => a x - b x) :=
  (h.pair i).seq (j := fun y => y.1 - y.2)
    ⟨1,.minus,fun _ => ⟨rfl,le_rfl⟩⟩

theorem scale {a : X → ℕ} {b : X → ℤ}
    (h : Fixed F a) (i : Fixed F b) : Fixed F (fun x => (a x:ℤ) * b x) :=
  (h.pair i).seq (j := fun y => (y.1:ℤ) * y.2)
    ⟨1,.scale,fun _ => ⟨rfl,le_rfl⟩⟩

theorem le {a : X → ℤ} {b : X → ℤ}
    (h : Fixed F a) (i : Fixed F b) : Fixed F (fun x => decide (a x ≤ b x)) :=
  (h.pair i).seq (j := fun y => decide (y.1 ≤ y.2))
    ⟨1,.le,fun _ => ⟨rfl,le_rfl⟩⟩

theorem inc {a : X → ℕ} {b : X → ℕ}
    (h : Fixed F a) (i : Fixed F b) : Fixed F (fun x => a x + b x) :=
  (h.pair i).seq (j := fun y => y.1 + y.2)
    ⟨1,.inc,fun _ => ⟨rfl,le_rfl⟩⟩

theorem dec {a : X → ℕ} {b : X → ℕ}
    (h : Fixed F a) (i : Fixed F b) : Fixed F (fun x => a x - b x) :=
  (h.pair i).seq (j := fun y => y.1 - y.2)
    ⟨1,.dec,fun _ => ⟨rfl,le_rfl⟩⟩

theorem times {a : X → ℕ} {b : X → ℕ}
    (h : Fixed F a) (i : Fixed F b) : Fixed F (fun x => a x * b x) :=
  (h.pair i).seq (j := fun y => y.1 * y.2)
    ⟨1,.times,fun _ => ⟨rfl,le_rfl⟩⟩

theorem lt {a : X → ℕ} {b : X → ℕ}
    (h : Fixed F a) (i : Fixed F b) : Fixed F (fun x => decide (a x < b x)) :=
  (h.pair i).seq (j := fun y => decide (y.1 < y.2))
    ⟨1,.lt,fun _ => ⟨rfl,le_rfl⟩⟩

theorem eq {a : X → ℕ} {b : X → ℕ}
    (h : Fixed F a) (i : Fixed F b) : Fixed F (fun x => decide (a x = b x)) :=
  (h.pair i).seq (j := fun y => decide (y.1 = y.2))
    ⟨1,.eq,fun _ => ⟨rfl,le_rfl⟩⟩

theorem get {a : X → Mem Y} {b : X → ℕ}
    (h : Fixed F a) (i : Fixed F b) : Fixed F (fun x => a x (b x)) :=
  (h.pair i).seq (j := fun y => y.1 (y.2))
    ⟨1,.get,fun _ => ⟨rfl,le_rfl⟩⟩

theorem div {a b : X → F} (h : Fixed F a) (i : Fixed F b) :
    Fixed F (fun x => a x / b x) := by
  apply (h.pair i).seq (j := fun y => y.1 / y.2)
  refine ⟨2,.divSafe,fun y => ?_⟩
  simp only [Code.run]
  split <;> simp_all

theorem quot {a b : X → ℕ} (h : Fixed F a) (i : Fixed F b) :
    Fixed F (fun x => a x / b x) := by
  apply (h.pair i).seq (j := fun y => y.1 / y.2)
  refine ⟨2,.quot,fun y => ?_⟩
  simp only [Code.run]
  split <;> simp_all

theorem rem {a b : X → ℕ} (h : Fixed F a) (i : Fixed F b) :
    Fixed F (fun x => a x % b x) := by
  apply (h.pair i).seq (j := fun y => y.1 % y.2)
  refine ⟨2,.rem,fun y => ?_⟩
  simp only [Code.run]
  split <;> simp_all

theorem put {a : X → Mem Y} {b : X → ℕ} {c : X → Y}
    (h : Fixed F a) (i : Fixed F b) (j : Fixed F c) :
    Fixed F (fun x => store (a x) (b x) (c x)) :=
  ((h.pair i).pair j).seq (j := fun y => store y.1.1 y.1.2 y.2)
    ⟨1,.put,fun _ => ⟨rfl,le_rfl⟩⟩

/-- Only a fixed, input-independent finite sum may be unrolled. -/
theorem unroll {ι : Type} (s : Finset ι) {a : ι → X → F}
    (h : ∀ i ∈ s, Fixed F (a i)) : Fixed F (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (lit (F := F) (X := X) 0)
  | @insert i t hi ih =>
    have l := h i (Finset.mem_insert_self ..)
    have r := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact (l.add r).congr (by intro x; rw [Finset.sum_insert hi])

/-- A finite coefficient table is implemented by a chain of comparisons
with scalar constants. It is part of the fixed program. -/
theorem table {n : ℕ} (a : Fin n → F) {i : X → ℕ} (hi : Fixed F i) :
    Fixed F (fun x => if h : i x < n then a ⟨i x,h⟩ else 0) := by
  let v := fun (j : Fin n) (x : X) => if i x = j.val then a j else 0
  apply (unroll Finset.univ (a := v) (fun j _ =>
    by_test (hi.eq (num j.val)) (lit (a j)) (lit 0))).congr
  intro x
  by_cases h : i x < n
  · rw [dite_eq_left h,Finset.sum_eq_single_of_mem (⟨i x,h⟩ : Fin n) (Finset.mem_univ _)]
    · simp [v]
    · intro j _ ne
      have hh : i x ≠ j.val := fun e => ne (Fin.ext e.symm)
      simp [v,hh]
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero (fun j _ => by
      have hh : i x ≠ j.val := by omega
      simp [v,hh])

end Fixed
end NR53
