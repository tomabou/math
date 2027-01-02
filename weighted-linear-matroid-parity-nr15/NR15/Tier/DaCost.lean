import NR15.Tier.CmStrip
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Strip
open NR53 Matrix Finset Skew Skew.Fan Rack Ordinary NR53.Force NR53.Force.Panel NR53.Force.Heavy
open scoped Classical
variable {F : Type} [Field F]
  {I : Type} {x : Heavy F} {y : Ids × Ids}
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F}
  {D : Fan I (Fin x.count) (Fin x.h)} {f : Fin x.p × Bool → I}
  {row : Bool ⊕ I → Bool} {num : Bool ⊕ I → ℕ} {k i n : ℕ}
  {J : Type*} {T : J → ℝ}

variable [DecidableEq F]
def slab (x : Heavy F) (k : ℕ) := x.tiny (rows x k)
theorem slab_dimensions (w : Size x) (k : ℕ) :
    ((slab x k)).r+4 ≤ 4*x.extent ∧ ((slab x k)).t+4 ≤ 4*x.spread ∧
    ((slab x k)).loom.r+1 ≤ 5*x.extent ∧ ((slab x k)).loom.r+1 ≤ 7*x.spread ∧
    ((slab x k)).loom.p ≤ 6*x.spread := by
  have p := take_bound x k
  have b : ((slab x k)).loom.b ≤ x.c+x.takeNo k := w.tokens (rows x k)
  have f := w.purePairs
  have g := w.groups
  have l := w.shared
  change x.c+x.takeNo k+4 ≤ 4*x.extent ∧
    x.d+0+4 ≤ 4*x.spread ∧
    2*(((slab x k)).loom.b+x.h)+2+1 ≤ 5*x.extent ∧
    2*(((slab x k)).loom.b+x.h)+2+1 ≤ 7*x.spread ∧
    ((slab x k)).loom.b+(x.h+(x.q+x.takeNo k+0+(x.p+2))) ≤ 6*x.spread
  unfold extent
  unfold spread at p ⊢
  omega

theorem slab_fee (w : Size x) (k : ℕ) :
    ((slab x k)).fee ≤ (111*x.work:ℕ) := by
  obtain ⟨r,t,u,b,v⟩ := slab_dimensions w k
  let a := ((slab x k)).loom.baseInput
  change a.rows+1 ≤ 5*x.extent at u
  change a.rows+1 ≤ 7*x.spread at b
  change a.pairs ≤ 6*x.spread at v
  have s : spanSize a+1 ≤ 19*x.spread := by unfold spanSize; omega
  have m : HI.levels a ≤ logFactor (64*x.spread) := by
    apply logFactor_mono
    unfold HI.span HI.room
    omega
  have q : (((slab x k)).r+4)*(((slab x k)).t+4)+HI.prepTime a ≤ 111*x.work := by
    calc
      _ ≤ (4*x.extent)*(4*x.spread)+(5*x.extent)*(19*x.spread)*logFactor (64*x.spread) :=
        Nat.add_le_add (Nat.mul_le_mul r t) (Nat.mul_le_mul (Nat.mul_le_mul u s) m)
      _ ≤ _ := by
        unfold work
        nlinarith [Nat.le_mul_of_pos_right (x.extent*x.spread) (logFactor_pos (64*x.spread))]
  unfold Panel.fee HI.runTime
  exact_mod_cast q

def wide (x : Heavy F) := (x.c+1)*(x.spread+x.b)*logFactor (64*(x.spread+x.b))
def total (x : Heavy F) := x.space*logFactor (64*(x.spread+x.b))

def tongue (x : Heavy F) := x.tiny (cols x)
theorem tongue_dimensions (w : Size x) :
    ((tongue x)).r+4 ≤ 4*(x.c+1) ∧ ((tongue x)).t+4 ≤ 4*(x.spread+x.b) ∧
    ((tongue x)).loom.r+1 ≤ 5*(x.c+1) ∧ ((tongue x)).loom.r+1 ≤ 7*(x.spread+x.b) ∧
    ((tongue x)).loom.p ≤ 6*(x.spread+x.b) := by
  have b : ((tongue x)).loom.b ≤ x.c+0 := w.tokens (cols x)
  have f := w.purePairs
  have g := w.groups
  have l := w.shared
  change x.c+0+4 ≤ 4*(x.c+1) ∧
    x.d+x.b+4 ≤ 4*(x.spread+x.b) ∧
    2*(((tongue x)).loom.b+x.h)+2+1 ≤ 5*(x.c+1) ∧
    2*(((tongue x)).loom.b+x.h)+2+1 ≤ 7*(x.spread+x.b) ∧
    ((tongue x)).loom.b+(x.h+(x.q+0+x.b+(x.p+2))) ≤ 6*(x.spread+x.b)
  unfold spread 
  omega

theorem tongue_fee (w : Size x) :
    ((tongue x)).fee ≤ (111*(wide x):ℕ) := by
  obtain ⟨r,t,u,b,v⟩ := tongue_dimensions w
  let a := ((tongue x)).loom.baseInput
  change a.rows+1 ≤ 5*(x.c+1) at u
  change a.rows+1 ≤ 7*(x.spread+x.b) at b
  change a.pairs ≤ 6*(x.spread+x.b) at v
  have s : spanSize a+1 ≤ 19*(x.spread+x.b) := by unfold spanSize; omega
  have m : HI.levels a ≤ logFactor (64*(x.spread+x.b)) := by
    apply logFactor_mono
    unfold HI.span HI.room
    omega
  have q : (((tongue x)).r+4)*(((tongue x)).t+4)+HI.prepTime a ≤ 111*(wide x) := by
    calc
      _ ≤ (4*(x.c+1))*(4*(x.spread+x.b))+(5*(x.c+1))*(19*(x.spread+x.b))*logFactor (64*(x.spread+x.b)) :=
        Nat.add_le_add (Nat.mul_le_mul r t) (Nat.mul_le_mul (Nat.mul_le_mul u s) m)
      _ ≤ _ := by
        unfold wide
        nlinarith [Nat.le_mul_of_pos_right ((x.c+1)*(x.spread+x.b)) (logFactor_pos (64*(x.spread+x.b)))]
  unfold Panel.fee HI.runTime
  exact_mod_cast q


theorem wide_le (x : Heavy F) : wide x ≤ total x := by
  apply Nat.mul_le_mul_right
  unfold Heavy.space
  nlinarith

theorem volume_le (x : Heavy F) : x.volume ≤ total x :=
  Nat.mul_le_mul_left _ (logFactor_mono (by omega))

theorem total_pos (x : Heavy F) : 0 < total x := x.volume_pos.trans_le (volume_le x)

end NR15.Strip

