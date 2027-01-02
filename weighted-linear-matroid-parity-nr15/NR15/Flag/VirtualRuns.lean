import NR53.PageBound
import NR53.TileSlices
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


def newGroup (σ : Mem ℕ) (i : ℕ) :=
  decide (i = 0) || decide (σ i = 0) || !(decide (σ (i-1) = σ i))

def divide (n : ℕ) (σ : Mem ℕ) : Table :=
  let x := enumerate (newGroup σ) n
  (x.1,tab (0,0) (x.1+1) (fun i => (0,if i = x.1 then n else x.2 i)))

local notation "D₀" => divide n σ
local notation "cuts" => enumerate (newGroup σ) n

theorem finish : at₀ (D₀) (D₀).1 = n := by
  unfold divide NR53.Postorder.Split.cut
  simp

theorem at_of_lt (p : i < (D₀).1) : at₀ (D₀) i = (cuts).2 i := by
  change i < (cuts).1 at p
  simp [divide,NR53.Postorder.Split.cut,Nat.lt_succ_of_lt p,p.ne]

theorem step (p : i < (D₀).1) : at₀ (D₀) i < at₀ (D₀) (i+1) := by
  rw [at_of_lt p]
  rcases eq_or_lt_of_le (Nat.add_one_le_of_lt p) with h|h
  · rw [h,finish]
    exact ((enumerate_spec _ _).valid _ p).1
  rw [at_of_lt h]
  exact Pages.enum_lt _ _ (Nat.lt_succ_self _) h

theorem strict (p : i < j) (b : j ≤ (D₀).1) :
    at₀ (D₀) i < at₀ (D₀) j := by
  rcases lt_or_eq_of_le b with h|rfl
  · rw [at_of_lt h,at_of_lt (p.trans h)]
    exact Pages.enum_lt _ _ p h
  rw [finish,at_of_lt p]
  exact ((enumerate_spec _ _).valid _ p).1

theorem start : at₀ (D₀) 0 = 0 := by
  by_cases h : 0 < n
  · have p : newGroup σ 0 = true := by simp [newGroup]
    obtain ⟨i,g,k⟩ := (enumerate_spec _ _).all _ h p
    change i < (D₀).1 at g
    have e := (at_of_lt g).trans k
    by_cases t : 0 < i
    · have y := strict t g.le
      omega
    simpa only [show i = 0 from by omega] using e
  have e : (D₀).1 = 0 := Nat.eq_zero_of_not_pos (fun w =>
    h ((Nat.zero_le _).trans_lt ((enumerate_spec _ _).valid _ w).1))
  have y : at₀ (D₀) 0 = n := by rw [← e,finish]
  omega

theorem excluded (p : k < (D₀).1)
    (h : at₀ (D₀) k < i) (v : i < at₀ (D₀) (k+1)) :
    σ i ≠ 0 ∧ σ (i-1) = σ i := by
  have y : i < n := by
    rcases eq_or_lt_of_le (Nat.add_one_le_of_lt p) with f|f
    · rwa [f,finish] at v
    rw [at_of_lt f] at v
    exact v.trans ((enumerate_spec _ _).valid _ f).1
  have g : newGroup σ i ≠ true := by
    intro r
    obtain ⟨j,u,w⟩ := (enumerate_spec _ _).all _ y r
    change j < (D₀).1 at u
    have m := (at_of_lt u).trans w
    rcases lt_trichotomy j k with t|t|t
    · exact (strict t p.le).not_ge (by omega)
    · subst j; omega
    rcases eq_or_lt_of_le (Nat.add_one_le_of_lt t) with q|q
    · rw [q] at v;omega
    have := strict q u.le
    omega
  simpa [newGroup,show i ≠ 0 from by omega] using g

theorem constant (p : k < (D₀).1)
    (h : at₀ (D₀) k ≤ i) (v : i < at₀ (D₀) (k+1)) :
    σ (at₀ (D₀) k) = σ i ∧ (σ i = 0 → i = at₀ (D₀) k) := by
  induction i, h using Nat.le_induction with
  | base => exact ⟨rfl,fun _ => rfl⟩
  | succ i h ih =>
    obtain ⟨b,e⟩ := excluded p (show at₀ (D₀) k < i+1 from by omega) v
    exact ⟨(ih (by omega)).1.trans e,fun z => (b z).elim⟩

theorem same (p : k < (D₀).1)
    (h : at₀ (D₀) k ≤ i) (v : i < at₀ (D₀) (k+1))
    (h₁ : at₀ (D₀) k ≤ j) (v₁ : j < at₀ (D₀) (k+1)) :
    σ i = σ j ∧ (σ i = 0 → i = j) := by
  obtain ⟨a,b⟩ := constant p h v
  obtain ⟨c,d⟩ := constant p h₁ v₁
  have e := a.symm.trans c
  exact ⟨e,fun z => (b z).trans (d (e.symm.trans z)).symm⟩

theorem grouped (v : Mem ℕ) (u : ∀ i j, i < n → j < n → σ i = σ j → σ i ≠ 0 → v i = v j) :
    Runs.Blocks n v (D₀) := by
  refine ⟨start,finish,fun _ => step,?_⟩
  intro k p i h t
  have g : at₀ (D₀) k ≤ Runs.tip (D₀) k := Nat.le_sub_one_of_lt (step p)
  have b : Runs.tip (D₀) k < at₀ (D₀) (k+1) := Nat.sub_lt (by have := step p;omega) (by omega)
  have w : at₀ (D₀) (k+1) ≤ n := by
    rcases eq_or_lt_of_le (Nat.add_one_le_of_lt p) with e|e
    · rw [e,finish]
    rw [at_of_lt e];exact (((enumerate_spec _ _).valid _ e).1).le
  obtain ⟨q,f⟩ := same p h t g b
  by_cases e : σ i = 0
  · exact congrArg _ (f e)
  exact u _ _ (t.trans_le w) (b.trans_le w) q e

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Stretch

