import FastLDMI.Audit.Coefficients
import FastLDMI.Audit.Matrices
import FastLDMI.MM.Main

/-!
A bank has one finite vector of programs. Its selected entry is
obtained by the paid integer comparisons of Bank.choose and one vector
read. A complete set of parameters contains two individual formulas and
one such bank. These data can be fixed before even the field is known.
-/
namespace FastLDMI.Audit.Static
open MM MM.Schur Coefficients

structure Registry where
  steps : ℕ
  positive : 0 < steps
  entries : Vector Fixed (steps + 1)

def registry (b : Bank) : Registry :=
  ⟨b.steps,b.pos,Vector.ofFn (fun j => fixed (b.seeds j))⟩

def Registry.bank (r : Registry) : Bank :=
  ⟨r.steps,r.positive,fun i => (r.entries.get i).seed⟩

theorem bank_registry (b : Bank) : (registry b).bank = b := by
  simp only [Registry.bank,registry,vec_get,seed_fixed]

structure Constants where
  wide : Fixed
  thin : Fixed
  menu : Registry

def constants (g : Kernels) : Constants :=
  ⟨fixed g.wide,fixed g.thin,registry g.menu⟩

def Constants.kernels (t : Constants) : Kernels :=
  ⟨t.wide.seed,t.thin.seed,t.menu.bank⟩

theorem kernels_constants (g : Kernels) : (constants g).kernels = g := by
  simp only [constants,Constants.kernels,bank_registry,seed_fixed]

theorem existence {ε : ℝ} (h : 0 < ε) :
    ∃ t : Constants, ∃ S T B C : ℝ, Realizes t.kernels ε S T B C := by
  obtain ⟨g,S,T,B,C,w⟩ := matrix_kernels h
  exact ⟨constants g,S,T,B,C,by rwa [kernels_constants]⟩

variable {F : Type} [Field F] {m n k : ℕ}

/-- The view Fixed.seed leaves the fixed entries in their original
positions. Product.run performs the actual field-value generation. -/
def Registry.run (r : Registry) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :=
  let d := Bank.choose r.steps N k
  let s := r.entries.get d.value
  let z := Product.run s.seed N X Y
  (⟨z.value,d.cost+1+1+1+z.cost⟩ : Result (Mat F m n))

theorem registry_exact (r : Registry) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :
    r.run N X Y = r.bank.run N X Y := by
  simp only [Registry.run,Product.run_exact]
  rfl

theorem bank_exact (b : Bank) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :
    (registry b).run N X Y = b.run N X Y := by
  rw [registry_exact,bank_registry]

theorem product_exact (s : Seed) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :
    Product.run (fixed s).seed N X Y = s.run N X Y := by
  rw [Product.run_exact,seed_fixed]

theorem elimination_exact [DecidableEq F] (s : Seed) (X : Rect F m n) :
    Audit.Stack.run (fixed s).seed X = eliminate s X := by
  rw [Audit.Stack.run_exact,seed_fixed]

end FastLDMI.Audit.Static
