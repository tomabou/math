import NR53.ScanIds

/-! Implicit singleton sets, and a path of strict links followed by
a self loop. No memory for a dense equivalence relation is used. -/
set_option autoImplicit false
namespace NR53.Union
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {e : V → ℕ} {b : V → V}
  {x y v : V}

abbrev Links := Mem ℕ × Mem ℕ × Mem ℕ

def empty : Links := (fun _ => 0,fun _ => 0,fun _ => 0)
def read (a : Mem ℕ) (i : ℕ) := if a i = 0 then i else a i-1

def up (h : Links) := read h.1
def mass (h : Links) (r : ℕ) := h.2.1 r + 1
def key (h : Links) := read h.2.2

def root (h : Links) (n i : ℕ) := scan i (fun _ => up h) n
def find (h : Links) (n i : ℕ) := key h (root h n i)
def link (h : Links) (i j k : ℕ) : Links :=
  (store h.1 j (i+1),store h.2.1 i (mass h i + h.2.1 j),store h.2.2 i (k+1))

inductive Path (h : Links) (i : ℕ) : ℕ → ℕ → Prop
  | nil : Path h i i 0
  | extend {j n : ℕ} (prior : Path h i j n) (step : up h j ≠ j) :
      Path h i (up h j) (n+1)

variable {h : Links} {i j l n : ℕ}

theorem Path.reach (a : Path h i j n) : root h n i = j := by
  induction a with
  | nil => rfl
  | extend p _ ih => simp only [root,scan] at ih ⊢;rw [ih]

theorem Path.found (a : Path h i j n) (z : up h j = j) (l : ℕ) (t : n ≤ l) :
    root h l i = j := by
  induction l, t using Nat.le_induction with
  | base => exact a.reach
  | succ k _ ih => exact (congrArg (up h) ih).trans z

theorem up_other (i j k : ℕ) (v : ℕ) (t : v ≠ j) :
    up (link h i j k) v = up h v := by simp [up,link,read,store_other _ _ t]

theorem Path.stays (a : Path h i j n) (l w k : ℕ) (z : up h l = l) :
    Path (link h w l k) i j n := by
  induction a with
  | nil => exact .nil
  | @extend m n p ne ih =>
    have u : m ≠ l := by rintro rfl; contradiction
    have e := up_other (h := h) w l k m u
    rw [← e]
    exact .extend ih (e ▸ ne)

theorem Path.longer (a : Path h i j n) (ne : l ≠ j) (k : ℕ) (z : up h j = j) :
    Path (link h l j k) i l (n+1) := by
  have eq : up (link h l j k) j = l := by simp [up,read,link]
  exact (congrArg (fun m => Path (link h l j k) i m (n+1)) eq).mp
    ((a.stays j l k z).extend (eq.symm ▸ ne))

end NR53.Union
