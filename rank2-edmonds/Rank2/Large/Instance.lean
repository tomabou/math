import Rank2.Large.Specialize

/-! A trial has immutable matrices. Across times its epoch changes
only through monotonically growing pivot windows, a shrinking right
image, and a shrinking set of active blocks. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Submodule Run Code Transfer Pencil

structure Instance (m : ℕ) (I J K : Type) where
  L : Matrix I (Line m) K
  C : Matrix (Line m) (Line m) K
  R : Matrix (Line m) J K

namespace Instance
variable {m a b : ℕ} {I J O K : Type} [Field K] [Fintype I] [Fintype J] [Fintype O]
  [DecidableEq I] [DecidableEq J] {g : Gauge K}
  {α β : Site m I J} {N N' : Matrix J J K} {p p' : Zones (Fin m)}
  {D : Instance m I J K} {x : Fin m → K}
  {Q : Matrix α.Z α.Y K} {L : Matrix O (Line m) K}

def Small (D : Instance m I J K) (g : Gauge K) (b : ℕ) :=
  Rank2.Small g b D.L ∧ Rank2.Small g b D.C ∧ Rank2.Small g b D.R

def epoch (D : Instance m I J K) (α : Site m I J) (p : Zones (Fin m))
    (N : Matrix J J K) : Epoch m J K :=
  ⟨D.C,space D.Cᵀ α.W ⊔ space D.Lᵀ α.Y,p.active,D.R*Nᵀ,⊤⟩

def movement (D : Instance m I J K) (x : Fin m → K) := res D.C (scales x)
def value (D : Instance m I J K) (x : Fin m → K) := D.L*D.movement x*D.R

def atSite (D : Instance m I J K) (α : Site m I J) (N : Matrix J J K)
    (x : Fin m → K) (Q : Matrix α.Z α.Y K) : Site.Snapshot α K :=
  ⟨D.L,D.C,D.R,D.movement x,Q,N⟩

def penalty (D : Instance m I J K) (α : Site m I J) :=
  fromRows (axes K α.W * D.C) (axes K α.Y * D.L)

omit [Fintype I] [DecidableEq I] in
theorem continues (hw : α.W ⊆ β.W) (hy : α.Y ⊆ β.Y) (hp : p.Later p')
    (h : Chart N α.Z (space D.Rᵀ α.W)) (h' : Chart N' β.Z (space D.Rᵀ β.W)) :
    (D.epoch α p N).Continues (D.epoch β p' N') := by
  refine ⟨rfl,sup_le_sup (space_mono _ hw) (space_mono _ hy),hp.down,?_,le_rfl⟩
  have he : N' * N = N' := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    exact h.absorb h' (space_mono _ hw) _
  have hf : D.R*N'ᵀ = D.R*Nᵀ*N'ᵀ := by
    rw [Matrix.mul_assoc,←Matrix.transpose_mul,he]
  change (D.R*N'ᵀ).mulVecLin.range ≤ (D.R*Nᵀ).mulVecLin.range
  rw [hf]
  exact mul_range _ _

theorem changes (h : Supported α.W (D.movement x)) (Q : Matrix α.Z α.Y K) :
    Rows ((D.atSite α N x Q).center - (D.epoch α p N).base) (D.epoch α p N).changes :=
  Rows.inner_diff h (Rows.from_space le_sup_left) (Rows.from_space le_sup_right) _ _ _

omit [Fintype O] in
theorem survey (h : Supported α.W (D.movement x)) (Q : Matrix α.Z α.Y K)
    (hp : p.Valid a) (hs : Separate p L) :
    Survey a p (D.epoch α p N) (D.atSite α N x Q).center 0 L :=
  ⟨hp,hs,.zero _ _ _,changes h Q,rfl,(by
    rw [ann,Matrix.transpose_zero,mulVecLin_zero,LinearMap.ker_zero]; rfl)⟩

omit [Fintype J] [DecidableEq J] in
theorem penalty_size (D : Instance m I J K) (α : Site m I J) :
    (D.penalty α).rank ≤ α.W.card + α.Y.card :=
  (rank_le_card_height _).trans (by simp)

omit [DecidableEq J] in
theorem penalty_rows (D : Instance m I J K) (α : Site m I J) (p : Zones (Fin m))
    (N : Matrix J J K) :
    (D.epoch α p N).changes ≤ (D.penalty α)ᵀ.mulVecLin.range := by
  apply sup_le
  · exact Rows.space_iff.mp (Rows.of_entry fun i => (Rows.self (D.penalty α)).entry (.inl i))
  · exact Rows.space_iff.mp (Rows.of_entry fun i => (Rows.self (D.penalty α)).entry (.inr i))

end Instance
end Rank2.Large
