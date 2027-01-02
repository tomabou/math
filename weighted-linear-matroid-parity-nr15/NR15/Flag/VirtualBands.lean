import NR15.Flag.VirtualRuns
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Stretch
open NR53.Postorder.Split NR53.Contacts.Remap
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m i j k l o t d : ℕ}
  {σ : Mem ℕ} {D : Table}
local notation "at₀" => NR53.Postorder.Split.cut


variable {f a : Mem ℕ}
def assess (D : Table) (i t u : ℕ) := if at₀ D t ≤ i then t+1 else u
def pointer (D : Table) (i : ℕ) := scan 0 (assess D i) D.1

theorem point (v : Runs.Blocks n a D) (p : t < D.1)
    (h : at₀ D t ≤ i) (u : i < at₀ D (t+1)) : pointer D i = t+1 := by
  have b (l : ℕ) (e : t < l) (y : l ≤ D.1) : scan 0 (assess D i) l = t+1 := by
    induction l with
    | zero => omega
    | succ l ih =>
      rw [scan,assess]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ e) with x|rfl
      · have b := u.trans_le (v.mono x (by omega))
        rw [ite_eq_right b.not_ge]
        exact ih x (by omega)
      exact ite_eq_left h
  exact b _ p le_rfl

theorem located (v : Runs.Blocks n a D) (h : i < n) :
    ∃ t < D.1, pointer D i = t+1 ∧ at₀ D t ≤ i ∧ i < at₀ D (t+1) := by
  obtain ⟨t,p,y,b⟩ := v.inside h
  exact ⟨t,p,point v p y b,y,b⟩

def pigment (D : Table) (f : Mem ℕ) (i : ℕ) (u : Mem ℕ) :=
  store u (f i) (pointer D i)

def color (n : ℕ) (D : Table) (f : Mem ℕ) := scan (fun _ => 0) (pigment D f) n

theorem colored (w : i < n)
    (h : ∀ k < n, i ≠ k → f i ≠ f k) : color n D f (f i) = pointer D i := by
  have b (l : ℕ) (e : i < l) (p : l ≤ n) : color l D f (f i) = pointer D i := by
    induction l with
    | zero => omega
    | succ l ih =>
      rw [color,scan,pigment]
      by_cases u : i = l
      · subst i;rw [store_same]
      rw [store,ite_eq_right (h _ p u)]
      exact ih (by omega) (by omega)
  exact b _ w le_rfl

theorem plain (w : ∀ i < n, f i ≠ j) : color n D f j = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [color,scan,pigment,store,ite_eq_right (w n (Nat.lt_succ_self _)).symm]
    exact ih (fun _ a => w _ (by omega))

structure Mapped (n m : ℕ) (f : Mem ℕ) : Prop where
  inside : ∀ i < n, f i < m
  asc : ∀ i j, i < j → j < n → f i < f j

namespace Mapped
variable (v : Mapped n m f)
include v

theorem inj (x : i < n) (y : j < n) (e : f i = f j) : i = j := by
  rcases lt_trichotomy i j with g|g|g
  · exact ((v.asc i j g y).ne e).elim
  · exact g
  exact ((v.asc j i g x).ne e.symm).elim

theorem read (x : i < n) : color n D f (f i) = pointer D i :=
  colored x (fun _ y e g => e (v.inj x y g))

theorem before (x : i < n) (y : j < n) (e : f i < f j) : i < j := by
  rcases lt_or_ge i j with p|p
  · exact p
  rcases lt_or_eq_of_le p with p|rfl
  · exact ((v.asc _ _ p x).not_ge e.le).elim
  omega

theorem consecutive (x : i < n) (y : j < n) (e : f j = f i + 1) : j = i+1 := by
  have u := v.before x y (by omega)
  by_contra h
  have k := v.asc (i+1) j (by omega) y
  have g := v.asc i (i+1) (by omega) (by omega)
  omega

theorem inferred (h : color n D f i ≠ 0) :
    ∃ j < n, f j = i ∧ color n D f i = pointer D j := by
  by_cases e : ∃ j < n, f j = i
  · obtain ⟨j,y,rfl⟩ := e
    exact ⟨j,y,rfl,v.read y⟩
  exact (h (plain (fun _ b p => e ⟨_,b,p⟩))).elim

end Mapped

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Stretch

