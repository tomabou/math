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

def Picture (b : ℕ) (L : Set (Fin n)) (C : Matrix (Fin n) (Fin n) F) (v : Grid F) :=
  ∀ i ∈ L, i.val < b → ∀ k ∈ L, v i.val k.val = C i k

def display (C : Matrix (Fin n) (Fin n) F) : Grid F :=
  fun i j => if h : i < n then if e : j < n then C ⟨i,h⟩ ⟨j,e⟩ else 0 else 0

theorem shown (b : ℕ) (L : Set (Fin n)) (C : Matrix (Fin n) (Fin n) F) :
    Picture b L C (display C) := by
  intro i _ _ k _
  simp [display]

def Painted (b : ℕ) (s : Fin n → ℤ) :=
  ∀ i k : Fin n, s i = s k → i.val < b → k.val < b

theorem shifted (d : Plate F n) (C : Matrix (Fin n) (Fin n) F) (j i k : Fin n) :
    Uncut.change C (d.lift j) i k =
    C i k + d.scalar k * C i j + d.scalar i * (C j k + d.scalar k * C j j) := by
  change d.lift j (axis F i) ⬝ᵥ C *ᵥ d.lift j (axis F k) = _
  rw [Plate.axis_at,Plate.axis_at,add_dotProduct,smul_dotProduct,smul_eq_mul,axis_dot,axis_dot,
    Matrix.mulVec_add,Matrix.mulVec_smul]
  change (C *ᵥ axis F k + d.scalar k • C *ᵥ axis F j) i + _ = _
  simp only [Pi.add_apply,Pi.smul_apply,Matrix.mulVec,smul_eq_mul,dot_axis]

theorem undo_dark (a : Painted b s) (t : D₀.Points h L) (e : D₀.Inside s j L P₀) :
    ∀ i ∈ L, i.val < b → factor h i ≠ 0 → j.val < b := by
  intro i l b u
  rw [factor,t.coeff i l] at u
  exact a i j (e.price i l u).2.symm b

theorem undo_eq (a : Painted b s) (t : D₀.Points h L) (e : D₀.Inside s j L P₀)
    (f : Picture b L C v) (u : j ∈ L) (l : i ∈ L) (w : i.val < b) (l' : i' ∈ L) :
    Uncut.change C (D₀.lift j) i i' = undo v h j i i' := by
  rw [shifted,undo,f i l w i' l', f i l w j u]
  by_cases r : factor h i = 0
  · have z : D₀.scalar i = 0 := (t.coeff i l).symm.trans r
    rw [r,z,zero_mul,zero_mul,factor,t.coeff i' l']
  have y := undo_dark a t e _ l w r
  rw [f _ u y _ l',f _ u y _ u,factor,factor,t.coeff i l,t.coeff i' l']


end NR15.Frost
