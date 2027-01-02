import NR15.Chart.Cell
import NR15.Digit.Bare
import NR15.Run.Compile
/-! The two by two coordinate change recorded at the first digit
frame is the inverse of the column operation in the axial table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Prime
open NR53 NR53.Phys NR53.Skew NR53.Front NR53.Wedge NR53.Branched
open NR53.Phase NR53.Ordinary NR53.Packing Finset Matrix
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p n h : ℕ}
  {J : Selection p} {S : Selection r} {A B : Mat F r p}
  {L : Prices r h} {c : Fin p → ℤ}

def step (a b : F) : Chart.Cell F :=
  if a = 0 then (a,Legs.unit b,1,0) else (Legs.unit a,b,0,1)

theorem nonzero (a b : F) : Chart.det2 (step a b) ≠ 0 := by
  unfold step
  split <;> simp [Chart.det2,Legs.unit_ne]

theorem act (a b u v x y : F) :
    Legs.change a b u v true * Chart.run (step a b) x y true +
    Legs.change a b u v false * Chart.run (step a b) x y false = v*y + u*x := by
  by_cases h : a = 0
  · simp only [Legs.change,h,ite_true,ite_false,step,Legs.second,Chart.run,Bool.false_eq_true]
    linear_combination (y) * Legs.first_mul b v
  simp only [Legs.change,ite_eq_right h,ite_true,ite_false,step,Legs.second,Chart.run,
    Bool.false_eq_true]
  linear_combination (x) * Legs.first_mul a u

def unitMap (A : Mat F r p) (q : Fin p → Fin r) (i : Fin p) :=
  step (A (q i) (i,false)) (A (q i) (i,true))

def change (A : Mat F r p) (q : Fin p → Fin r) : Chart.Change F p :=
  Chart.axes (U:=unitMap A q) (fun _ => nonzero _ _)

theorem mat_eq (A : Mat F r p) (q : Fin p → Fin r) :
    Chart.rewriteMat A (change A q) = Legs.table A q := by
  apply Matrix.mulVec_injective
  funext z
  obtain ⟨x,rfl⟩ := (change A q).vec.surjective z
  rw [Chart.rewrite_mul,LinearEquiv.symm_apply_apply]
  funext i
  change (A *ᵥ x) i = (Legs.table A q *ᵥ Chart.plane (unitMap A q) x) i
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool]
  exact sum_congr rfl (fun j _ => (act _ _ _ _ _ _).symm)

def pair (x : Legs.Data F) (g : Mem ℕ) (i : ℕ) :=
  step (x.1.2.1 (g i) (2*i)) (x.1.2.1 (g i) (2*i+1))

def labels (x : Legs.Data F) : Chart.Marks F :=
  tab (0,0,0,0) x.1.pairs (pair x (Legs.leaders x))

theorem marks (x : Legs.Data F) (L : Prices x.1.rows h) (pos : 0 < x.1.rows)
    (eq : ∀ i, L.price i = x.2 i.val) :
    ∃ U : Chart.Change F x.1.pairs, Chart.Shows (labels x) U ∧
      Chart.rewriteMat x.1.matrix U = (Legs.normalized x).matrix := by
  obtain ⟨q,_,g⟩ := Legs.leader x L pos eq
  refine ⟨change x.1.matrix q,?_,?_⟩
  · intro z
    funext ⟨i,b⟩
    change Chart.run (labels x i.val) (z (i,false)) (z (i,true)) b =
      Chart.run (unitMap x.1.matrix q i) (z (i,false)) (z (i,true)) b
    rw [labels,tab_in _ _ i.isLt,unitMap,pair,← g i]
    rfl
  rw [mat_eq]
  ext j ⟨i,b⟩
  have l : 2*i.val+leg b < 2*x.1.pairs := by unfold leg;split <;> omega
  change _ = (Legs.beginTable x).1 j.val (2*i.val+leg b)
  simp only [Legs.beginTable,Legs.make,Legs.table,Input.matrix,
    Matrix.of_apply,g,rectangle_in _ j.isLt l,Legs.cell]
  rw [show (2*i.val + leg b)/2 = i.val by unfold leg;split <;> omega,
    show decide ((2*i.val + leg b)%2 = 1) = b from by cases b <;> simp [leg,Nat.add_mod]]
  rfl

end NR15.Digit.Prime
