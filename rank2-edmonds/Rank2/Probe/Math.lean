import Rank2.Retain.Outside
/-! An annihilator report for a transposed restriction tests all of
its possible target columns. -/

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

namespace Lens
variable {s : Layout m q} {H : Flat q K} {u₀ v₀ : Line q → K} {g : Gauge K} {h h' : ℕ}
  {z : Fin d → K} {α β : Fin 2}

theorem arrange (S : Area m) : ∃ s : Layout m S.card, s.area = S := by
  obtain ⟨s,_,h⟩ := (Layout.empty m S.card).enlarge S (by simp)
  exact ⟨s,by simpa using h⟩

def view (S : Area m) : Layout m S.card := (arrange S).choose

@[simp] theorem area (S : Area m) : (view S).area = S := (arrange _).choose_spec

def Correct (s : Layout m q) (B : Mid m K) (a : T → K) (H : Flat q K) :=
  Layout.Reported s Bᵀ (replicateCol Unit a) H

theorem transpose (s : Layout m q) (B : Mid m K) : s.core Bᵀ = (s.core B)ᵀ := by
  simp [Layout.core,Matrix.transpose_mul,Matrix.mul_assoc]

theorem column (s : Layout m q) (v : T → K) (J : Type) :
    s.right (replicateCol J v) = replicateCol J (s.slice v) := by
  ext ⟨l,r⟩ j
  cases hl : s.slot l with
  | none => rw [Layout.right_void hl];simp [Layout.slice,hl]
  | some i => rw [Layout.right_eq hl];simp [Layout.slice,hl]

theorem Correct.test (hs : Correct s B a H) (u : T → K) :
    H.In (s.slice u) ↔ Clip B (replicateCol Unit u) s.area a := by
  rw [Layout.clip,Layout.Reported.exact hs,transpose,column,column,Quiet,Quiet,silent_swap]
  simp only [Matrix.transpose_transpose];rfl

theorem Correct.out (hs : Correct s B a H) (v : T → K) :
    H.In (s.slice (B *ᵥ v)) ↔ Stops B s.area a v := by
  have he : B * replicateCol Unit v = replicateCol Unit (B *ᵥ v) := by ext; rfl
  rw [Stops,he,hs.test]

theorem parts (D : Matrix T J K) :
    Clip B D S a ↔ ∀ j, Clip B (replicateCol Unit (D.col j)) S a := by
  simp only [clip_iff]
  constructor
  · intro hh j
    ext i _
    exact congrFun (congrFun hh i) j
  · intro hh
    ext i j
    exact congrFun (congrFun (hh j) i) ()

theorem Correct.total (hs : Correct s B a H) (D : Matrix T J K) :
    Clip B D s.area a ↔ ∀ j, H.In (s.slice (D.col j)) := by
  simp only [parts D,hs.test]

theorem Correct.rules (hs : Correct s B a H) (u : T → K) :
    (∀ i : s.Pin, u i.val = H.wt (s.index i) * u (s.peer H.toRoute i)) ↔ H.In (s.slice u) :=
  (Layout.Reported.rules hs _).trans (s.clip Bᵀ (replicateCol Unit a) u) |>.trans (Layout.Reported.exact hs _).symm

end Lens
end Rank2.Local

