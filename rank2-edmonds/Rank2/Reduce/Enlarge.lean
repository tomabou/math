import Rank2.Reduce.Match
import Rank2.Forest.Compatible

/-! A saved forest record remains valid under extension of the area.
We reset only the previously unused slots. -/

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
open Forest
variable {g : Gauge K} {h b' : ℕ} {Y : Memory q p} {R : EntryTable m p K} {u' : Probe p K}

def clean (s : Layout m q) (z : Fin q → K) (l : Fin q) := if s.slot l = none then 0 else z l

theorem clean_bound (s : Layout m q) (h₂ : 2 ≤ b') (hz : Stage.Bounded g b' z) :
    Stage.Bounded g b' (s.clean z) := by
  intro l
  rw [clean]
  split
  · exact (height_zero g).trans h₂
  · exact hz l

theorem clean_lift (st : s.Extends t) (z : Fin q → K) :
    t.lift (s.clean z) = s.lift z := by
  funext i
  apply Finset.sum_congr rfl
  intro l _
  cases hl : s.slot l with
  | none => simp [clean,hl]
  | some j => simp [clean,hl,st hl]

theorem retain (st : s.Extends t) (hy : Y.Compatible (s.core B) (s.right R) u') :
    Y.Compatible (t.core B) (t.right R) u' := by
  have live (l : Fin q) (hl : Y.forest.active l = true) : ∃ i, s.slot l = some i := by
    cases hh : s.slot l with
    | some i => exact ⟨i,rfl⟩
    | none =>
      exfalso
      apply hy.live _ hl
      ext a b
      simp only [Internal.col_apply,Matrix.mul_apply,right_void hh,zero_mul,
        Finset.sum_const_zero,Matrix.zero_apply]
  apply hy.extend
  constructor
  · intro l o hl ho
    obtain ⟨i,hi⟩ := live l hl
    obtain ⟨j,hj⟩ := live o ho
    ext a b
    simp only [Internal.block_apply,core_eq hi hj,core_eq (st hi) (st hj)]
  · intro l hl a b
    obtain ⟨i,hi⟩ := live l hl
    rw [right_eq hi,right_eq (st hi)]

def start (s : Layout m q) (B : Mid m K) (z : Fin q → K) :=
  res (s.core B) (scales z)

structure Parked (g : Gauge K) (b : ℕ) (s : Layout m q) (Y : Memory q p)
    (B : Mid m K) (R : EntryTable m p K) (z : Fin q → K) (u : Probe p K) : Prop where
  center : Stage.Bounded g b z
  probe : Small g (Y.allowance b) u
  valid : regular (s.core B) (scales z)
  stored : Y.Compatible (advance (s.core B) (s.start B z))
    (moveR (s.core B) (s.start B z) (s.right R)) u

theorem blank (g : Gauge K) (s : Layout m q) (B : Mid m K) (R : EntryTable m p K)
    (h₂ : 2 ≤ b') : Parked g b' s (Memory.empty q p) B R 0 0 := by
  refine ⟨fun _ => (height_zero g).trans h₂,Memory.empty_bound _ _,?_,Memory.empty_compatible _ _ _⟩
  simp [scal_zero,regular]

theorem Parked.enlarge (hy : Parked g b' s Y B R z u') (h₂ : 2 ≤ b') (st : s.Extends t) :
    Parked g b' t Y B R (s.clean z) u' := by
  have hr := hy.valid
  have he : regular (t.core B) (scales (s.clean z)) := by
    rw [← regular_iff,clean_lift st,regular_iff]
    exact hr
  refine ⟨s.clean_bound h₂ hy.center,hy.probe,he,?_⟩
  have h₁ := hy.stored
  unfold start at h₁ ⊢
  rw [← moved (of_regular hr),← movedR (of_regular hr)] at h₁
  rw [← moved (of_regular he),← movedR (of_regular he),clean_lift st]
  exact retain st h₁
end Layout
end Rank2.Local
