import NR15.Flag.PulseRay
import NR15.Flag.RectTiles
/-! Physical part of a two-colour replay. Only the pivot name,
a designated pin for its reading, the charges, and the two flag
programs are present in the chronological entries. -/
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

abbrev Entry (F : Type) := Event F × ℕ × ℕ × Mem F
abbrev Run (F : Type) := ℕ × Mem (Entry F)
abbrev Job (F : Type) := (Ids × Ids) × (Run F × ℕ × Bool) × Grid F

def rows (x : Job F) := x.1.1
def cols (x : Job F) := x.1.2
def path (x : Job F) := x.2.1.1
def depth (x : Job F) := (path x).1
def cap (x : Job F) := x.2.1.2.1
def back (x : Job F) := x.2.1.2.2
def old (x : Job F) := x.2.2
def pass (x : Job F) (t : ℕ) := visit (depth x) (back x) t
def here (x : Job F) (t : ℕ) := (path x).2 (pass x t)
def band (x : Job F) (t : ℕ) := (here x t).1.1
def pivot (x : Job F) (t : ℕ) := (here x t).2.1
def num (y : Ids) := scatter y.1 y.2 (fun i => i+1) (fun _ => 0)

def cost (x : Job F) (i t : ℕ) :=
  let z := (here x t).2.2.2 ((rows x).2 i)
  if back x then z else -z

def charge (z : Job F × Mem ℕ) (i t : ℕ) :=
  if z.2 (pivot z.1 t) = 0 then 0 else cost z.1 i t

def position (z : Job F × Mem ℕ) (t : ℕ) := z.2 (pivot z.1 t) - 1

def start (x : Job F) (i j : ℕ) := old x ((cols x).2 j) ((rows x).2 i)

def chart (x : Job F) : Shear.Chart F :=
  ((((rows x).1,(cols x).1),depth x,cap x),
    (tab 0 (depth x) (position (x,num (rows x))),
      rectangle (rows x).1 (depth x) (charge (x,num (rows x)))),
    ((fun _ => 0),tab (0,0) (depth x) (band x)),
    rectangle (rows x).1 (cols x).1 (start x))

def move (n : ℕ) (e : Bool) (t : ℕ) := if e then n-t else t

variable {x : Job F} {y : Ids} {d : Mem (Event F)}

theorem numbered (h : Set.InjOn y.2 (range y.1)) (p : i < y.1) :
    num y (y.2 i) = i+1 :=
  scatter_on p (fun _ t e => by rw [h (mem_range.mpr p) (mem_range.mpr t) e])

theorem absent (p : i ∉ Tile.names y) : num y i = 0 :=
  scatter_off fun _ t e => p (mem_image.mpr ⟨_,mem_range.mpr t,e.symm⟩)

theorem tip (h : t < depth x) : Shear.tip (chart x) t = num (rows x) (pivot x t)-1 :=
  tab_in _ _ h

theorem coef (p : i < (rows x).1) (h : t < depth x) :
    Shear.coef (chart x) i t = charge (x,num (rows x)) i t :=
  rectangle_in _ p h

theorem covers (h : t < depth x) : Shear.bands (chart x) t = band x t := tab_in _ _ h

theorem project (p : ∀ i < depth x, ((path x).2 i).1 = d (o+i)) :
    Pulse.Project (chart x) d o (back x) := by
  intro i h
  change i < depth x at h
  change Shear.bands (chart x) (pass x i) = _
  rw [pass,covers (visit_lt h),band,here,pass,visit_visit h,p _ h]

end NR15.Flag.Aux.Sluice

