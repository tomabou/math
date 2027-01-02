import NR15.Flag.LaneConvex

/-! The row and column lists select persistent names. Each stage
may live at an arbitrary position in the wire log, and physical
arm positions can change between stages. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lane
open NR53 NR15.Run Roster Finset
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t a b L : ℕ}


abbrev Stage (F : Type) := Meta F × Mem ℕ × Grid F × Mem F
abbrev Tray (F : Type) := (Ids × Ids × Ids) × (ℕ × ℕ × ℕ) × Mem (Stage F)

def rows (x : Tray F) := x.1.1.1
def cols (x : Tray F) := x.1.2.1.1
def len (x : Tray F) := x.1.2.2.1
def mode (x : Tray F) := x.2.1.1
def level (x : Tray F) := x.2.1.2.1
def cap (x : Tray F) := x.2.1.2.2
def stage (x : Tray F) (t : ℕ) := x.2.2 (x.1.2.2.2 t)
def arm (x : Tray F) (t i : ℕ) := (stage x t).2.1 (x.1.1.2 i)
def values (x : Tray F) (t j : ℕ) := (stage x t).2.2.1 (x.1.2.1.2 j)
def pivots (x : Tray F) (t j : ℕ) := (stage x t).2.2.2 (x.1.2.1.2 j)
def hit (x : Tray F) (i t : ℕ) :=
  event (stage x t).1 (mode x) (level x) t (arm x t i)
def stride (x : Tray F) := width (mode x) (level x)

def table (x : Tray F) := grid (false,0,(0:F)) (rows x) (len x) (hit x)

def problem (x : Tray F) : Assembly.Task F :=
  ((((rows x,cols x),len x,stride x * len x),table x,fun _ _ => 0),cap x,level x)

def request (x : Tray F) : Assembly.Task F × Tray F := (problem x,x)
def read (a : (Tray F × ℕ) × ℕ) :=
  let x := a.1.1
  let k := a.1.2
  let t := k / stride x
  ask (stage x t).1 (mode x) (k - stride x*t) (values x t a.2) (pivots x t a.2)

def increase (x : Tray F) (i j t : ℕ) :=
  slice (stage x t).1 (mode x) (level x) t (arm x t i) (values x t j) (pivots x t j)

variable {x : Tray F}

theorem event_eq (u : i < rows x) (w : t < len x) :
    (problem x).1.2.1 i t = hit x i t := by
  change table x _ _ = _
  rw [table,grid,tab_in _ _ u,tab_in _ _ w]

theorem legal_rows (x : Tray F) : Assembly.LegalRows (problem x).1 := by
  intro i u t w m
  rw [event_eq u w] at m ⊢
  exact legal m w

def Ordered (x : Tray F) :=
  ∀ t < len x, sorted (stage x t).1 (mode x) (rows x) (arm x t)

theorem convex (h : Ordered x) : Assembly.Convex (problem x).1 := by
  intro _ _ i a j b k c p q u w
  obtain ⟨t,v,r,e⟩ := p
  obtain ⟨s,y,d,g⟩ := q
  rw [event_eq a v] at r e
  rw [event_eq b y] at d g
  have l : t = s := separate r d (e.trans g.symm)
  subst s
  have z := chained (L:=level x) (t:=t) (h _ v) i a j b k c u w r d (e.trans g.symm)
  refine ⟨_,v,?_⟩
  rw [event_eq c v]
  exact ⟨z.1,z.2.trans g⟩

theorem query (x : Tray F) (i j t : ℕ) :
    (if (hit x i t).1 then (hit x i t).2.2 * read ((x,(hit x i t).2.1),j) else 0) =
      increase x i j t := by
  unfold increase slice
  dsimp only
  change _ = if (hit x i t).1 then _ else _
  split
  next h =>
    obtain ⟨k,v,e⟩ := local_key h
    have l : (hit x i t).2.1 / stride x = t := by
      rw [hit,e]; exact (unpack v).1
    simp only [read,l]
    rfl
  rfl

end NR15.Flag.Lane
