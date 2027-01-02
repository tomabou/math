import NR15.Root.VaultBuild

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Vault
open NR53 NR15.Run Finset NR15.Root.Port
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.RangeCheck NR53.Skew Matrix Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {M K B : Matrix I I F} {S T U Q R X W : Finset I}
    {e : I → ℕ} {χ : I → Bool} {i j k : I} {o : ℕ} {D D₀ D₁ : Factors F}
    {n m q r a b : ℕ} {A L C : Grid F} {s t : Stack} {ids js : Mem ℕ}
    {δ η ε : ℝ}
variable {φ : Fin s.1 ≃ ↥Q} {z : Product F}

def nil (M : Grid F) : Factors F := ((0,M),fun _ _ => 0,fun _ _ => 0)

def joinAt (D : Factors F) (n q : ℕ) (z : Product F) : Factors F :=
  ((width D + q,base D),
    rectangle n (width D + q) fun i j =>
      if j < width D then Port.left D i j else z.2.1 i (j-width D),
    rectangle (width D + q) n fun i j =>
      if i < width D then Port.right D i j else z.2.2 (i-width D) j)

@[simp] theorem nil_access (A : Grid F) (i j : ℕ) : access (nil A) i j = A i j := by
  simp [access,Port.width,base,nil,dot,Port.left]

theorem join_cell (D : Factors F) (n q : ℕ) (z : Product F) (u : a < n) (v : b < n) :
    access (joinAt D n q z) a b = access D a b - dot z.2.1 z.2.2 q a b := by
  let G := joinAt D n q z
  change base D a b - dot (Port.left G) (Port.right G) (width D + q) a b = _
  rw [access,sub_sub]
  congr 1
  unfold dot
  rw [Fin.sum_univ_eq_sum_range (fun i => Port.left G a i * Port.right G i b),
    Fin.sum_univ_eq_sum_range (fun i => Port.left D a i * Port.right D i b),
    Fin.sum_univ_eq_sum_range (fun i => z.2.1 a i * z.2.2 i b),sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i m
    have e := mem_range.mp m
    have h : i < width D + q := by omega
    simp only [Port.left,Port.right,G,joinAt,rectangle_in _ u h,rectangle_in _ h v,if_pos e]
  apply sum_congr rfl
  intro i m
  have e := mem_range.mp m
  have h : width D + i < width D + q := by omega
  have a₀ : ¬width D + i < width D := by omega
  simp only [Port.left,Port.right,G,joinAt,rectangle_in _ u h,rectangle_in _ h v,if_neg a₀,
    Nat.add_sub_cancel_left]

structure Represents (e : I → ℕ) (K : Matrix I I F) (S Q : Finset I) (s : Stack)
    (φ : Fin s.1 ≃ ↥Q) (z : Product F) : Prop extends Ordered e Q s φ where
  inv : ∀ i j, z.1 i.val j.val = (Schur.block K Q)⁻¹ (φ i) (φ j)
  factor : ∀ i ∈ S, ∀ j, z.2.1 (e i) j.val = Schur.left K Q i (φ j)
  row : ∀ j ∈ S, ∀ i, z.2.2 i.val (e j) = K (φ i) j

theorem Ordered.built (d : Ordered e Q s φ) (v : Visible D e K S)
    (q₀ : Q ⊆ S) (b₀ : Scope e S n) (x : Nonsingular K Q) (a₀ : Alt K) :
    Represents e K S Q s φ (build D s n) :=
  ⟨d,fun i j => congrFun (congrFun (d.inv v q₀ b₀ x) i) j,
    fun _ h _ => d.factor v q₀ b₀ x a₀ h _,fun _ h i => d.row v q₀ b₀ i h⟩

end NR15.Root.Vault
