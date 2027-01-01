import FastLDMI.Execution.Stored.Origin

/-! # Rows of finite width for all saved positions of the cache -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K V W T I : Type} {m i n x y N u : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K] {σ : Slate.Solver K}

structure Contents (V W K : Type) where
  width : ℕ
  work : Manual.Script V W K
  keys : V → Fin width → Option (Manual.Node V K)
  entries : V → Fin width → Option (Recipe V W K)
  matrix : Matrix W W K
  transpose : Matrix W W K

def Contents.value (σ : Slate.Solver K) (c : Contents V W K) :
    Cache.Memory V W K :=
  (c.work,
   fun i k => if h : k < c.width then c.keys i ⟨k,h⟩ else none,
   fun i k => if h : k < c.width then (c.entries i ⟨k,h⟩).map (Recipe.item σ) else none,
   c.matrix,c.transpose)

def ClosedAt (l : ℕ) (x : Cache.Memory V W K) :=
  ∀ i k, l ≤ k → x.2.1 i k = none ∧ x.2.2.1 i k = none

theorem Contents.closed (σ : Slate.Solver K) (c : Contents V W K) :
    ClosedAt c.width (c.value σ) := by
  intro i k h
  simp only [value,dif_neg (Nat.not_lt.mpr h),and_self]

theorem Contents.sound (σ : Slate.Solver K) (c : Contents V W K) :
    CellAudit.Stored σ (c.value σ) := by
  intro i k t h
  by_cases u : k < c.width
  · simp only [value,dif_pos u] at h
    obtain ⟨e,_,s⟩ := Option.map_eq_some_iff.mp h
    exact (origin_iff _ _).mpr ⟨e,s⟩
  · simp only [value,dif_neg u] at h
    contradiction

end
end FastLDMI.Saved
