import NR15.Flag.SluicePrint
import NR15.Flag.SluiceTrace
/-! Keep the physical targets and the frozen pivot names as two
readable overlays of the caller's grid. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Sluice
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t : ℕ} {c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {x : Job F} {y : Ids} {d : Mem (Event F)}

abbrev Page (F : Type) := (Job F × Mem ℕ) × Answer F
def setup (x : Job F) : Page F := ((x,num (rows x)),result x)
def label (x : Job F) (t : ℕ) := ((path x).2 t).2.2.1
def labels (x : Job F) : Ids := (depth x,tab 0 (depth x) (label x))
def data (a : Page F) : Copy F := (a.1.1.1,a.2.1,old a.1.1)
def pivots (a : Page F) : Copy F :=
  ((labels a.1.1,cols a.1.1),rectangle (depth a.1.1) (cols a.1.1).1 (pin a),old a.1.1)
def runAll (x : Job F) := (copy (data (setup x)),copy (pivots (setup x)))

theorem labels_at (h : t < depth x) : (labels x).2 t = label x t := tab_in _ _ h

variable (s : Law x n) {W : ℕ → Grid F} (a₀ : Walk x W) (a₁ : Each x W)
    (probes : Set.InjOn (cols x).2 (range (cols x).1))
    (tags : Set.InjOn (label x) (range (depth x)))

theorem stable (h : i ∉ Tile.names (rows x)) :
    (runAll x).1 j i = old x j i :=
  copy_off (z:=data (setup x)) (fun e => h e.2)

theorem off (h : ∀ t < depth x, i ≠ label x t) :
    (runAll x).2 j i = old x j i := by
  apply copy_off (z:=pivots (setup x))
  intro e
  obtain ⟨u,g,b⟩ := mem_image.mp e.2
  have y : u < depth x := mem_range.mp g
  exact h u y (b.symm.trans (labels_at y))

include s a₀ a₁ probes
theorem target (p : i ∈ Tile.names (rows x)) (q : j ∈ Tile.names (cols x)) :
    (runAll x).1 j i = W (ending x) j i := by
  obtain ⟨i,h,rfl⟩ := mem_image.mp p
  obtain ⟨j,k,rfl⟩ := mem_image.mp q
  exact (copy_on (z:=data (setup x)) s.indexes probes (mem_range.mp h) (mem_range.mp k)).trans
    (terminal s a₀ a₁ (mem_range.mp h) (mem_range.mp k))

include tags
theorem reading (h : t < depth x) (q : j ∈ Tile.names (cols x)) :
    (runAll x).2 j (label x t) = read (rows x) (W t j) (((path x).2 t).2.1) := by
  obtain ⟨j,k,rfl⟩ := mem_image.mp q
  have l : Set.InjOn (labels x).2 (range (depth x)) := by
    intro i u j v a
    rw [labels_at (mem_range.mp u),labels_at (mem_range.mp v)] at a
    exact tags u v a
  have f := copy_on (z:=pivots (setup x)) l probes h (mem_range.mp k)
  change (runAll x).2 _ ((labels x).2 t) =
    rectangle (depth x) (cols x).1 (pin (setup x)) t j at f
  rw [labels_at h,rectangle_in _ h (mem_range.mp k)] at f
  exact f.trans (pinned s a₀ a₁ h (mem_range.mp k))

end NR15.Flag.Aux.Sluice

