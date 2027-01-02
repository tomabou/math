import NR15.Tier.SrPulse

/-! The same two commands transport any chosen family of future probes.
The arithmetic work is linear in the number of displayed entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}

def rowStep (e : Held.Offset F) (u : Mem F) (i : ℕ) :=
  u i + (e (i+1)).2 * u ((e (i+1)).1 - 1)

def rowMove (z : Cabinet F) (c : Command F) (u : Mem F) :=
  rowStep (offsets z c true) (rowStep (offsets z c false) u)

def sample (z : Cabinet F) (c : Command F) (l : ℕ) (g : Grid F) :=
  rectangle l (cols z) (fun i => rowMove z c (g i))

def Copied (u : Mem F) (x : Fin n → F) := ∀ i, u i.val = x i

theorem image {α : Fin n → Fin n} {v : Fin n → F} {e : Held.Offset F}
    (r : Directions a α v e) (q : Copied u x) :
    Copied (rowStep e u) (fun i => x i + v i * x (α i)) := by
  intro i
  unfold rowStep
  rw [q i,r.entry]
  by_cases h : v i = 0 <;> simp [pointer,h,q _]

theorem move (w : Look R z P) (q : Copied u x) :
    Copied (rowMove (thin z) (nextCmd z) u) (TickMatrix w *ᵥ x) := by
  have t := image (enter w) q
  have y : (fun i => x i + closing w i * x (w.guide.stage.pin i)) = w.guide.pullRow x := by
    funext i
    change _ = x ⬝ᵥ w.guide.vec i
    rw [w.guide.coeff_pin,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,closing]
    simp [sub_eq_add_neg]
  rw [y] at t
  rw [TickMatrix,← Matrix.mulVec_mulVec,slide_vector,unfold_ray]
  have e := image (leave w) t
  intro i
  exact (e i).trans (w.peel.ray_at _ i).symm

theorem sample_ok (w : Look R z P) (j : ℕ) (h : j < k) (q : Copied (g j) x) :
    Copied (sample (thin z) (nextCmd z) k g j) (TickMatrix w *ᵥ x) := by
  intro i
  rw [sample,rectangle_in _ h (show i.val < cols (thin z) from i.isLt.trans_eq w.state.root.data.length.symm)]
  exact move w q i

theorem jump_transport (w : Look R z P) (C : Matrix (Fin n) (Fin n) F) :
    jump w C = transport (TickMatrix w) C := by
  have h : rotate w.guide C = transport (slide w.guide) C := transport_change _ _
  rw [jump,h,TickMatrix,← transport_comp]
  exact transport_change _ _

end NR15.Small.Screen
