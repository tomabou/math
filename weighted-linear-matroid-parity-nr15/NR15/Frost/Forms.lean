import NR15.Frost.Layer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}

def Stable (L : Set (Fin n)) (u : Fin n → Fin n → F) :=
  ∀ x y, Within L x → Within L y → colsMap u x = colsMap u y → x = y

theorem faithful (a : Function.Injective M) :
    Stable L (fun i => M (axis F i)) := by
  have e : colsMap (fun i => M (axis F i)) = M := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact colsMap_axis _ _
  unfold Stable
  rw [e]
  exact fun _ _ _ _ => @a _ _

theorem below (a : Stable L u₀) (e : D₀.Inside s j L P₀)
    (r : Phys.Children Q root j L D₀ u₀ u₁) (t : i ∈ L) :
    Stable (D₀.cell (D₀.pin i)) u₁ := by
  intro x y f g v
  have k := e.subset _ (e.child i t)
  have a₁ (x) (h : Within L x) : colsMap u₀ x = D₀.lift j (colsMap u₁ x) := by
    refine h.same (N:=(D₀.lift j).comp (colsMap u₁)) ?_
    intro l u
    rw [LinearMap.comp_apply,colsMap_axis,colsMap_axis,r.entry _ u]
  have z := f.widen k
  have b := g.widen k
  exact a _ _ z b (by rw [a₁ _ z,a₁ _ b,v])

theorem Stable.lift (a : Stable L u₀) (r : Phys.Tree Q root h j L u₀)
    (t : i ∈ L) : ∃ x, Within L x ∧ colsMap u₀ x = axis F i := by
  let V := confined F L
  have m : ∀ x ∈ V, colsMap u₀ x ∈ V := by
    intro x f
    refine Within.applied f ?_
    intro l u
    rw [colsMap_axis]
    exact r.local_row _ u
  let d : V →ₗ[F] V := (colsMap u₀).restrict m
  have b : Function.Injective d := fun x y e =>
    Subtype.ext (a _ _ x.property y.property (congrArg Subtype.val e))
  obtain ⟨z,b₁⟩ := LinearMap.surjective_of_injective b ⟨axis F i,Within.simple t⟩
  exact ⟨z.val,z.property,congrArg Subtype.val b₁⟩


end NR15.Frost
