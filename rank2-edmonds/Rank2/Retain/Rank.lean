import Rank2.Retain.Check
import Rank2.Large.ReachSpec
import Rank2.Large.Specialize

/-! The original equations span the full annihilator. Omitting a
group or a column has a bounded rank cost. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}
open Finset
open scoped Classical
variable {s : Shelf m k} {f f' : Jobs m}
variable {E E' : Finset (Line m)} {G : Area m} {φ : K →+* F} {uF : Line m → F}

def Flat.matrix (H : Flat m K) : Mid m K := of H.axis

def Flat.rows (H : Flat m K) (i : Fin m) : Matrix (Fin 2) T K :=
  of fun α => H.axis (i,α)

def Flat.retain (H : Flat m K) (G : Area m) (i : Fin m) :=
  if i ∈ G then H.rows i else 0

theorem Flat.project (hv : H.In v) : H.matrixᵀ *ᵥ v = v := by
  ext e
  simp [mulVec,dotProduct,matrix,axis,ite_mul,hv e,eq_comm]

theorem Clean.full (hl : Clean g h B D l) :
    2*m ≤ (normals l ∅).rank + l.flat.matrix.rank := by
  have he : (normals l ∅)ᵀ.mulVecLin.ker ≤ l.flat.matrixᵀ.mulVecLin.range := by
    intro a ha
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVec_transpose] at ha
    exact ⟨a,Flat.project (from_normal hl ha)⟩
  have hr := Nat.add_le_add_left (Submodule.finrank_mono he)
    (Module.finrank K (normals l ∅)ᵀ.mulVecLin.range)
  rw [LinearMap.finrank_range_add_finrank_ker,Module.finrank_pi] at hr
  rw [← Matrix.rank_transpose,← Matrix.rank_transpose l.flat.matrix,Matrix.rank,Matrix.rank]
  simpa [Line,mul_comm] using hr

theorem normals_loss (l : Log m K) (E : Finset T) :
    (normals l ∅).rank ≤ (normals l E).rank + E.card := by
  let W : Mid m K := diagonal fun e => if e ∈ E then 1 else 0
  have hw : W.rank = E.card := by
    simp [W,rank_diagonal,Fintype.card_subtype]
  have he : normals l ∅ = normals l E + normals l ∅ * W := by
    ext i e
    by_cases hh : e ∈ E <;> simp [W,Matrix.mul_diagonal,normals,hh]
  exact he ▸ (rank_sum_le _ _).trans (Nat.add_le_add_left
    ((rank_mul_le_right ..).trans hw.le) _)

theorem Flat.absent (hv : H.Valid) (hi : i ∉ H.toRoute.groups) (α : Fin 2) (e : T) :
    H.axis (i,α) e = 0 := by
  apply support_axis hv
  exact fun he => hi (Route.groups_eq.mpr ⟨_,he⟩)

theorem Flat.retain_loss (hv : H.Valid) (G : Area m) :
    H.matrix.rank ≤ (Large.pile (H.retain G)).rank + 2*(H.toRoute.groups \ G).card := by
  let U := H.toRoute.groups \ G
  have hr : (proj U K).rank = 2*U.card := by
    change (Forest.mask (bit U) K).rank = _
    simp [Forest.rank_mask,Forest.count,bit]
  have he : H.matrix = Large.pile (H.retain G) + proj U K * H.matrix := by
    ext ⟨i,α⟩ r
    by_cases hi : i ∈ G
    · simp [U,matrix,Large.pile,retain,hi,rows,proj,mask]
    by_cases hj : i ∈ H.toRoute.groups
    · simp [U,matrix,Large.pile,retain,hi,rows,proj,mask,hj,-Route.groups_eq]
    · simp [U,matrix,Large.pile,retain,hi,rows,proj,mask,absent hv hj]
  calc
    _ = (Large.pile (H.retain G) + proj U K * H.matrix).rank := congrArg Matrix.rank he
    _ ≤ _ := (rank_sum_le _ _).trans (Nat.add_le_add_left ((rank_mul_le_left ..).trans hr.le) _)

end Rank2.Local

