import NR15.Slope.Aggregate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Slope

open NR53 NR53.Wedge NR53.Front NR53.Phys NR53.Repair NR53.Repair.Actual.Middle
open NR15.Run Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H k d t R o i₀ j₀ : ℕ}
  {i j l : Fin n} {p : Mouth.Scale} {a a₀ a₁ : Bank.Old F n} {χ : Fin n → Bool}
  {g g' u : Fin n → Fin n} {S E : Set (Fin n)} {f m : Mem Bool} {w : Mem ℕ}
  {z z₀ : Pencil F} {x : Cabinet F} {A : Grid F}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {v : Actual.Middle.Layer F n} {ι : Type*} {T : ι → ℝ}
  {root : Fin n → Fin n} {V : ℕ → Fin n → F}

abbrev Scan (F : Type) := (Mouth.Scale × Mem Bool) × (Mem Bool × ℕ) × Pencil F

def form (x : Scan F) : Batch := (x.1.1,x.2.2.dims.1,x.2.2.pin)

def tally (x : Scan F) := collect x.1.1 x.2.2.pin x.2.2.dims.1
def test (y : (Scan F × Mem ℕ) × ℕ) :=
  let x := y.1.1
  let i := y.2
  let j := x.2.2.pin i
  let v := y.1.2 j
  x.1.2 i && x.2.1.1 i && decide (0 < (x.2.2.stack j).1) &&
    decide (x.1.1.2.2 < v) && decide (3*x.2.1.2 < 4*v)

def locate (x : Scan F) := seek test (x,tally x) x.2.2.dims.1

theorem paid_tally : Quick F (fun x : Scan F => x.2.2.dims.1) tally :=
  Quick.bind _ (f:=form) (by unfold form Pencil.pin Pencil.segment Pencil.dims; circuit)
    paid_collect (fun _ => rfl)

theorem fixed_test : Fixed F (test (F:=F)) := by
  unfold test Pencil.stack Pencil.pin Pencil.segment
  simp only [show (3:ℕ)=2+1 from rfl,show (4:ℕ)=2+2 from rfl,add_mul,two_mul,one_mul]
  circuit

theorem paid_locate : Quick F (fun x : Scan F => x.2.2.dims.1 + 1) locate := by
  have u := Quick.seeked (b:=fun _ => 0) (Quick.fixed _ (fixed_test (F:=F)))
    (n:=fun x => x.1.2.2.dims.1) (by unfold Pencil.dims; circuit)
  have s := u.enlarge (e':=fun x => x.1.2.2.dims.1+1)
    (fun x => by simp)
  exact (paid_tally.enlarge (fun _ => Nat.le_succ _)).step s

end NR15.Slope
