import NR15.Revive.Resume

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}

def families (b : Board) := tab 0 (extent b) (family b)
def marks (b : Board) := tableKeys ((extent b,transit b),families b)
def chief (b : Board) := seed (marks b)
def sites (b : Board) := leaders (cols b) (chief b)

theorem origin (b : Board) : Origin (cols b) (chief b) :=
  (registration (fun _ => tr_iff) (fun _ h => (row.mp (sub b h)).1) (families b)).1

theorem chief_eq (h : i ∈ cols b) (g : j ∈ cols b) :
    chief b i = chief b j ↔ family b i = family b j := by
  have v := (registration (V:=cols b) (fun _ => tr_iff)
    (fun _ h => (row.mp (sub b h)).1) (families b)).2 i h j g
  rw [families,tab_in _ _ (row.mp (sub b h)).1,tab_in _ _ (row.mp (sub b g)).1] at v
  exact v.symm

theorem chief_family (h : i ∈ cols b) : family b (chief b i) = family b i :=
  (chief_eq ((origin b).mem _ h) h).mp ((origin b).fixed _ h)

theorem chief_mem (h : i ∈ cols b) : chief b i ∈ sites b := (origin b).self_mem h

theorem sites_col (h : i ∈ sites b) : i ∈ cols b :=
  ((origin b).leaders_iff.mp h).1

theorem chief_spec (h : i ∈ sites b) : chief b i = i :=
  ((origin b).leaders_iff.mp h).2

theorem quick_marks :
    Quick F extent marks := by
  have h := Quick.fixed (F:=F) extent Fixed.var
  have m := tab_quick (F:=F) (n:=extent) (z:=fun _ => 0)
    (f:=fun x => family x.1 x.2) (by circuit) (by circuit) (by circuit)
  exact (((h.thenFixed (g:=extent) (by circuit)).pair quick_transit).pair m).after
    quick_keys fun _ => le_rfl

theorem Legal.old (h : Legal b D) : Saved b D (marks b) := by
  refine ⟨origin b,⟨(origin b).toHeads,?_⟩,fun _ g _ v => (chief_eq g v).mpr⟩
  intro i a
  refine ⟨1,fun j u _ => ?_⟩
  rw [one_mul]
  exact (h.same _ a _ ((origin b).mem _ a) (chief_family a).symm).2 _ u

theorem Legal.sites (h : Legal b D) (v : j ∈ cols b) :
    ink b (chief b j) = ink b j ∧ axis b D (chief b j) = axis b D j := by
  obtain ⟨x,e⟩ := h.same _ ((origin b).mem _ v) _ v (chief_family v)
  refine ⟨x,funext fun i => ?_⟩
  by_cases m : i ∈ rows b
  · exact e i m
  have a (j) : axis b D j i = 0 := by_contra fun g => m (axis_mem g).1
  rw [a,a]


end NR15.Gate
