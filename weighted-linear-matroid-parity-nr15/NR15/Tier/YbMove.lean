import NR15.Tier.XtAgree
import NR15.Tier.YaSplit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

variable {T₀ : Finset (Fin n)} {init : Fin n → ℤ}
  {Y'' : Type} {u'' : Route F n Y''}

open NR15.Vote
variable {z₁ : Fin n → F} {l' m' : ℕ}

variable {k' t' : ℕ} {cap : ℤ}

open NR15.Coat

open NR53.Branched.Reduce.Peel Wedge.Spin.Fold
variable {w' : Route F n (Fin n)}

variable {v₂ w₂ : Route F n (Fin n)} {ℓ l₂ m₂ : ℕ}

variable {stops : Set ℕ} {δ : ℤ}

variable {r₀ : Route F n (Fin n)}
local notation "S₀" => Season r₀ u' v₂ w₂ color m m' l' π init h G stops μ δ

open NR15.Filtered
variable {A B : ℕ → Prop} {a₁ b₁ : ℕ} {R : ℕ → ℕ → Prop}


def shearAt (u : Route F n Y) (k : ℕ) := changeAt (u.top k) (u.col k)

theorem shear_commute (a : Row u color k) (b : Row u color l')
    (p : ∀ i, i ∈ u.zone k → i ∉ u.zone l') :
    Commute (shearAt u k) (shearAt u l') := by
  have x : u.col l' (u.top k) = 0 :=
    Classical.byContradiction fun h => p _ a.held (b.support _ h).1
  have y : u.col k (u.top l') = 0 :=
    Classical.byContradiction fun h => p _ (a.support _ h).1 b.held
  have f (s : Fin n) (w : Fin n → F) (i : Fin n) (v : Fin n → F) (e : v s = 0) :
      changeAt s w * changeAt i v = changeAt s w + vecMulVec v (Pi.single i 1) := by
    rw [show changeAt i v = 1 + vecMulVec v (Pi.single i 1) from rfl,Matrix.mul_add,
      Matrix.mul_one,Matrix.mul_vecMulVec,fixed_column _ _ e]
  change changeAt _ _ * changeAt _ _ = changeAt _ _ * changeAt _ _
  rw [f _ _ _ _ x,f _ _ _ _ y,changeAt,changeAt,add_right_comm]

theorem quiet_commute (a : Row u color k)
    (p : ∀ i ∈ u.zone k, ∀ j, G i j = (1 : Matrix (Fin n) (Fin n) F) i j)
    (d : ∀ i j, G i j ≠ 0 → j ∈ u.zone k → i ∈ u.zone k) :
    Commute G (shearAt u k) := by
  have y : G *ᵥ u.col k = u.col k := by
    ext i
    by_cases h : i ∈ u.zone k
    · rw [← Matrix.one_mulVec (u.col k)]
      simp only [Matrix.one_mulVec]
      have z := congrFun (Matrix.one_mulVec (u.col k)) i
      rw [← z]
      simp only [Matrix.mulVec,dotProduct,p i h]
    have t : u.col k i = 0 := Classical.byContradiction fun f => h (a.support _ f).1
    rw [t,Matrix.mulVec,dotProduct]
    apply sum_eq_zero
    intro j _
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (fun g =>
      Classical.byContradiction fun x => h (d i j g (a.support _ x).1)))
  have z : Pi.single (u.top k) (1:F) ᵥ* G = Pi.single (u.top k) 1 := by
    rw [Matrix.single_vecMul,one_smul]
    ext i
    simpa [Matrix.one_apply,Pi.single_apply,eq_comm] using p _ a.held i
  unfold Commute SemiconjBy shearAt changeAt
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,y,z]

theorem product_unit (q : RunsTo u color m) :
    IsUnit (chain (shearAt u) A m) :=
  Filtered.unit (fun _ h _ => change_unit (q _ h).off)

theorem product_basis (q : RunsTo u color m) (base : u.basis 0 = LinearMap.id) :
    u.basis m = Matrix.toLin' (chain (shearAt u) (fun _ => True) m)ᵀ := by
  induction m with
  | zero =>
    rw [base]
    ext i j
    simp
  | succ m ih =>
    have s := q m (Nat.lt_succ_self _)
    rw [taken (A:=fun _ => True) trivial,s.move,ih (fun _ h => q _ (Nat.lt_succ_of_lt h))]
    apply LinearMap.ext
    intro x
    simp only [shearAt,LinearMap.comp_apply,Matrix.toLin'_apply,Matrix.transpose_mul,Matrix.mulVec_mulVec]

end NR15.Radius
