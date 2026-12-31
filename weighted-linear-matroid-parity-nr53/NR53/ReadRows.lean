import NR53.Jump
import NR53.Tables
import NR53.GridCost
import NR53.FixedLogic

/-! Terminal readout for a rectangular block of trial rows, including
zero rows and unbounded prices. False means there is no finite cost. -/
set_option autoImplicit false
namespace NR53.Trials
open Skew Skew.Hubs Wedge
variable {F : Type} [Field F] [DecidableEq F]

section

abbrev Block (F : Type) := (ℕ × ℕ) × Grid F × Mem ℤ × ℤ × ℕ

def key (x : Block F) (j : ℕ) := (0:ℤ) - x.2.2.1 j
def nz (x : Block F) (i j : ℕ) := !(decide (x.2.1 i j = 0))
def indices (x : Block F) :=
  tab 0 x.1.1 (fun i => largest (nz x i) (key x) x.1.2)

def price (x : Block F) (j : ℕ) := x.2.2.1 j - x.2.2.2.1
def cell (x : Block F) (k : Mem ℕ) (i : ℕ) : Bool × ℤ :=
  let v := price x (k i)
  if decide (k i < x.1.2) && nz x i (k i) && decide (v ≤ x.2.2.2.2)
  then (true,v) else (false,0)

def report (x : Block F) := tab (false,0) x.1.1 (cell x (indices x))

def Good (P : ℤ → Prop) (a : Bool × ℤ) :=
  (a.1 = true ↔ ∃ v, P v) ∧ (a.1 = true → BestPrice P a.2)

def trial (x : Block F) (i : ℕ) (j : Fin x.1.2) := x.2.1 i j.val
def costs (x : Block F) (j : Fin x.1.2) := x.2.2.1 j.val

variable {x : Block F} {i : ℕ} {P : ℤ → Prop}

theorem at_row (a : i < x.1.1) (b : trial x i ≠ 0) :
    indices x i < x.1.2 ∧ nz x i (indices x i) = true ∧
    Bid (costs x) x.2.2.2.1 (trial x i) (price x (indices x i)) := by
  obtain ⟨j,v⟩ := dot_separates b
  have d : nz x i j.val = true := by simpa [nz,trial] using v
  rw [indices,tab_in _ _ a]
  have l := largest_bound (nz x i) (key x) x.1.2
  let k := largest (nz x i) (key x) x.1.2
  have m : k < x.1.2 := by unfold k; have := j.isLt; omega
  have h := (largest_spec _ (key x) _ _ j.isLt d).1
  refine ⟨m,h,fun u e => ?_,⟨k,m⟩,?_,rfl⟩
  · have q : nz x i u = true := by simpa [nz,trial] using e
    have r := (largest_spec _ (key x) _ _ u.isLt q).2
    change (0:ℤ) - x.2.2.1 u ≤ 0 - x.2.2.1 k at r
    change x.2.2.1 k - x.2.2.2.1 ≤ x.2.2.1 u - x.2.2.2.1
    omega
  · change x.2.1 i k ≠ 0
    simpa [nz,k] using h

theorem blank (a : i < x.1.1) (b : trial x i = 0) (c : ∀ v, ¬ P v) :
    Good P (report x i) := by
  rw [report,tab_in _ _ a,cell]
  have v : ∀ j < x.1.2, nz x i j = false := by
    intro j u
    have t : x.2.1 i j = 0 := congrFun b ⟨j,u⟩
    simp [nz,t]
  by_cases h : indices x i < x.1.2
  · simp [h,v _ h,Good,c]
  · simp [h,Good,c]

theorem terminal {t M : ℕ} {r w : ℤ}
    (a : i < x.1.1) (m : Bid (costs x) x.2.2.2.1 (trial x i) w)
    (h : Jump P t r w) (n : -(M:ℤ) ≤ r) (d : M+x.2.2.2.2+2 ≤ t)
    (c : ∀ v, P v → v ≤ x.2.2.2.2) :
    Good P (report x i) := by
  obtain ⟨j,b,_⟩ := m.2
  obtain ⟨y,e,q⟩ := at_row a (fun v => b (congrFun v _))
  obtain ⟨f,g,_⟩ := h.finish n d c
  rw [report,tab_in _ _ a,cell]
  simp only [q.unique m,y,decide_true,e,Bool.true_and,decide_eq_true_eq]
  split
  next u => exact ⟨iff_of_true rfl (f.mp u),fun _ => g u⟩
  next u => exact ⟨iff_of_false Bool.false_ne_true (mt f.mpr u),fun z => (Bool.false_ne_true z).elim⟩

end

/-! One scalar minimum per test row. The tests do not alter the
trajectory. They can be concatenated as a rectangular block. -/
section
variable {I : Type*} {T : I → ℝ}

theorem report_cost (x : I → Block F) (b : Budget T)
    (m : ∀ i, ((x i).1.1:ℝ)*((x i).1.2+1:ℝ) ≤ T i) :
    Paid F x (fun i => report (x i)) T := by
  have d := Fixed.var (F := F) (X := Block F)
  have a := Fixed.var (F := F) (X := (Block F × ℕ) × ℕ)
  have v := ((a.fst.fst.snd.fst.get a.fst.snd).get a.snd).isZero.neg
  have e := (Fixed.int 0).minus (a.fst.fst.snd.snd.fst.get a.snd)
  have q := d.fst.fst.tableMax d.fst.snd v e x b m
  have r := Fixed.var (F := F) (X := Block F × Mem ℕ)
  have y := Fixed.var (F := F) (X := (Block F × Mem ℕ) × ℕ)
  have g := y.fst.fst
  have k := y.fst.snd.get y.snd
  have p := (g.snd.snd.fst.get k).minus g.snd.snd.snd.fst
  have j := ((g.snd.fst.get y.snd).get k).isZero.neg
  have h := ((k.lt g.fst.snd).both j).both (p.le g.snd.snd.snd.snd.asInt)
  have z := (Fixed.bit (F := F) false).pair (Fixed.int (X := Block F × Mem ℕ) 0)
  exact (Paid.input.pair q).seq (r.fst.fst.fst.payTab z
    (h.branch ((Fixed.bit true).pair p) ((Fixed.bit false).pair (.int 0))) _ b
    (by
      intro i
      change ((x i).1.1:ℝ) ≤ T i
      exact (le_mul_of_one_le_right (by positivity) (by simp)).trans (m i)))

end

end NR53.Trials
