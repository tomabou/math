import NR15.Flag.Sluice
/-! The price of each live row is translated to a common origin
at the time at which it enters. It stays fixed through all prior
steps, so their chronological reversal also has a price witness. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Sluice
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t u v a b r : ℕ} {c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {x : Job F} {y : Ids} {d : Mem (Event F)}

def time (x : Job F) (t : ℕ) := move (depth x) (back x) t

theorem pass_lt (h : t < depth x) : pass x t < depth x := visit_lt h

theorem touch (h : t < depth x) :
    time x t = pass x t ∧ time x (t+1) = pass x t + 1 ∨
    time x t = pass x t + 1 ∧ time x (t+1) = pass x t := by
  unfold time move pass visit
  split <;> omega

structure Mark (y : Ids) (a : Entry F) (q v : Mem ℤ) : Prop where
  diag : a.2.1 ∈ Tile.names y → a.2.2.2 a.2.1 = 0
  fixed : ∀ i ∈ Tile.names y, a.2.1 ≠ i → v i = q i
  cover : a.2.1 ∈ Tile.names y → ∀ i ∈ Tile.names y, a.2.2.2 i ≠ 0 →
     a.1.1.1 ≤ q i ∧ q i ≤ a.1.1.2

structure Law (x : Job F) (n : ℕ) : Prop where
  indexes : Set.InjOn (rows x).2 (range (rows x).1)
  present : 0 < (rows x).1
  mark : ∃ q : Grid ℤ, ∀ i < depth x, Mark (rows x) ((path x).2 i) (q i) (q (i+1))
  positive : 0 < cap x
  inner : depth x ≤ cap x
  width : min (cols x).1 (rows x).1 ≤ cap x * cap x
  horizontal : (cols x).1 ≤ n
  vertical : (rows x).1 ≤ n

variable (s : Law x n)

theorem named (p : i < y.1) : y.2 i ∈ Tile.names y := mem_image.mpr ⟨_,mem_range.mpr p,rfl⟩

theorem silent (h : t < depth x) (p : i < (rows x).1)
    (z : pivot x t ∉ Tile.names (rows x)) : Shear.coef (chart x) i t = 0 := by
  rw [coef p h]
  exact ite_eq_left (absent z)

include s

theorem Law.pin (h : t < depth x) (p : i < (rows x).1)
    (z : pivot x t = (rows x).2 i) : Shear.tip (chart x) t = i := by
  rw [tip h,z,numbered s.indexes p];rfl

theorem Law.valid (h : t < depth x) :
    Shear.tip (chart x) t < (rows x).1 ∧
    (pivot x t ∈ Tile.names (rows x) →
      (rows x).2 (Shear.tip (chart x) t) = pivot x t) := by
  by_cases e : pivot x t ∈ Tile.names (rows x)
  · obtain ⟨i,w,r⟩ := mem_image.mp e
    rw [s.pin h (mem_range.mp w) r.symm]
    exact ⟨mem_range.mp w,fun _ => r⟩
  rw [tip h,absent e]
  exact ⟨s.present,fun w => (e w).elim⟩

theorem Law.regular : Shear.Regular (chart x) := by
  refine ⟨fun _ h => (s.valid h).1,?_⟩
  intro t h
  change t < depth x at h
  obtain ⟨w,m⟩ := s.valid h
  by_cases y : pivot x t ∈ Tile.names (rows x)
  · obtain ⟨q,z⟩ := s.mark
    have d : (here x t).2.2.2 (pivot x t) = 0 := (z _ (pass_lt h)).diag y
    rw [coef w h]
    simp only [charge,cost,m y,d,neg_zero,ite_self]
  exact silent h w y

end NR15.Flag.Aux.Sluice

