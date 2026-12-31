import Rank2.Reduce.Select

/-! Exact transport between an ambient clip and its small table, including
all field extensions and nonempty or empty lists of rows. -/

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

namespace Layout
variable {s t : Layout m q} {l o : Fin q} {z : Fin q → K} {α β : Fin 2}

theorem core_map (s : Layout m q) (f : K →+* F) (B : Mid m K) :
    (s.core B).map f = s.core (B.map f) := by
  simp only [core,Matrix.map_mul,Matrix.transpose_map,E_map]

theorem right_map (s : Layout m q) (f : K →+* F) (D : Matrix T J K) :
    (s.right D).map f = s.right (D.map f) := by
  simp only [right,Matrix.map_mul,Matrix.transpose_map,E_map]

theorem row_map (s : Layout m q) (f : K →+* F) (a : Line m → K) :
    (replicateRow Unit (s.slice a)).map f = (replicateRow Unit a).map f * s.E F := by
  rw [←s.slice_eq,Matrix.map_mul,E_map]

theorem matching (s : Layout m q) (f : K →+* F) {u : Fin q → F}
    (hr : regular ((s.core B).map f) (scales u)) (a : T → K) (D : Matrix T J K) :
    (replicateRow Unit a).map f * res (B.map f) (scales (s.lift u)) * D.map f =
    (replicateRow Unit (s.slice a)).map f * res ((s.core B).map f) (scales u) *
      (s.right D).map f := by
  rw [core_map] at hr
  rw [scale,Internal.restrict_transfer _ (of_regular hr),row_map,core_map,right_map]
  rfl

theorem clip (s : Layout m q) (B : Mid m K) (D : Matrix T J K) (a : T → K) :
    Clip B D s.area a ↔ Quiet (s.core B) (s.right D) (s.slice a) := by
  constructor
  · intro h
    have hr := good (s.core B)
    have he := hr
    rw [core_map,← regular_iff] at he
    exact (s.matching _ hr a D).symm.trans (h.test _ (s.out _) he)
  · intro h
    apply clip_iff.mpr
    obtain ⟨u,hu⟩ := s.onto (rad_within s.area K)
    have hr := rad_good s.area B
    rw [←hu,regular_iff,← core_map] at hr
    dsimp only
    rw [←hu,s.matching _ hr]
    exact Silent.test h _ _ (of_regular hr)

theorem resolved {Z : Mid q K} (hr : Resolves (s.core B) (scales z) Z) :
    res B (scales (s.lift z)) = s.E K * Z * (s.E K)ᵀ := by
  rw [scale,(Internal.restrict_res _ hr).res_eq]

theorem moved {Z : Mid q K} (hr : Resolves (s.core B) (scales z) Z) :
    s.core (advance B (res B (scales (s.lift z)))) = advance (s.core B) Z := by
  rw [resolved hr]
  simp only [core,advance,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]

theorem movedR {Z : Mid q K} (hr : Resolves (s.core B) (scales z) Z) (D : Matrix T J K) :
    s.right (moveR B (res B (scales (s.lift z))) D) = moveR (s.core B) Z (s.right D) := by
  rw [resolved hr]
  simp only [core,right,moveR,Matrix.mul_add,Matrix.mul_assoc]

end Layout
end Rank2.Local
