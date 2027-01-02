import NR15.Root.Detect

/-! Both orientations of the small-side rectangle are scanned.
All incidences of one group use its physical pin as integer key. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew NR53.Skew.Hubs Matrix Finset NR53.Front
variable {F H U : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {k l : H} {i j : Fin n} {x : Data F} {u : Desk F}

def lamp (a : MapData F) (i j : ℕ) :=
  decide (rateAt a i = -1) && decide (markAt a i ≠ markAt a j) &&
    decide (row a.1 (i,markAt a i,factorAt a i) j ≠ 0)

def Throw (g : Guide E) (i j : Fin n) :=
  g.active i ∧ g.point i ≠ g.point j ∧ D.B j ⬝ᵥ g.vec i ≠ 0

theorem active : g.velocity i = -1 ↔ g.active i := by
  classical
  rw [Guide.velocity]
  split_ifs <;> simp_all

theorem motion : g.velocity i ≠ 0 ↔ ¬E.dark (R.ofAxis i) := by
  classical
  by_cases d : E.dark (R.ofAxis i)
  · simp [Guide.velocity,g.still d,d]
  simp [Guide.velocity,d]; split <;> decide

theorem flash (a : InputOK R x) (z : Shows (x,u) g) :
    lamp (x,u) i.val j.val ↔ Throw g i j := by
  simp only [lamp,Bool.and_eq_true,decide_eq_true_eq,z.speed,z.pin,z.value,
    Front.row,a.mat,Throw,active,Guide.vec,dotProduct_sub,dotProduct_smul,dot_axis,
    smul_eq_mul,Ne,Fin.val_inj]
  tauto

def pair (flip : Bool) (n a : ℕ) : ℕ × ℕ :=
  if flip then (a/n,a%n) else (a%n,a/n)

def record (a : MapData F) (flip : Bool) :=
  bucket (fun t => markAt a (pair flip a.1.1.1 t).1)
    (fun t => lamp a (pair flip a.1.1.1 t).1 (pair flip a.1.1.1 t).2)
    (a.1.1.1 * a.1.1.2)

def marks (a : MapData F) := (record a false, record a true)
def unlit (b : Mem ℕ × Mem ℕ) (k : ℕ) := decide (b.1 k = 0) && decide (b.2 k = 0)
end NR15.Root.Path
