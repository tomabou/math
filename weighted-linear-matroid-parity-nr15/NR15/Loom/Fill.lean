import NR15.Loom.Fixed
import NR15.Loom.Live
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Loom

open NR53 NR53.Front NR15.Rake Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem ℕ}

theorem apply_cell (d : Layout) (b a : Grid F) (k i j : ℕ) :
    applyAt d b k a i j = if index d k = (i,j) then b i j else a i j := by
  unfold applyAt changeCell
  by_cases t : (index d k).1 = i
  · by_cases w : (index d k).2 = j
    · simp [show index d k = (i,j) from Prod.ext t w,store_same]
    · simp [Prod.ext_iff,t,w,store_same,store_other _ _ (Ne.symm w)]
  simp [Prod.ext_iff,t,store_other _ _ (Ne.symm t)]

theorem viewed (d : Layout) (b : Grid F) (k i j : ℕ) :
    scan (fun _ _ => 0) (applyAt d b) k i j =
      if ∃ r < k, index d r = (i,j) then b i j else 0 := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    simp only [scan,apply_cell,ih,Nat.exists_lt_succ_right]
    by_cases t : index d k = (i,j) <;> simp [t]

theorem lies (n m : ℕ) (f : Mem ℕ) (h i j : ℕ) :
    enumerated (layout n m f h) i j ↔ live n m f h i j := by
  refine ⟨?_,covered⟩
  rintro ⟨k,p,q⟩
  have a := valid p
  rw [q] at a
  exact a

theorem wrote {b : Grid F} (p : ∀ i < m, ∀ j < n, f i = h → f j = h → b i j = 0) :
    fill (layout n m f h) b = rectangle m n b := by
  funext i j
  rw [fill,viewed]
  classical
  have e : (∃ k < size (layout n m f h), index (layout n m f h) k = (i,j)) ↔ live n m f h i j := lies ..
  simp only [e]
  by_cases t : i < m
  · by_cases v : j < n
    · rw [rectangle_in b t v]
      by_cases w : f i = h
      · by_cases u : f j = h
        · simp [live,w,u,p i t j v w u]
        simp [live,t,v,u]
      simp [live,t,v,w]
    simp [live,rectangle,t,v,le_of_not_gt v]
  simp [live,rectangle,t,le_of_not_gt t]


end NR15.Loom
