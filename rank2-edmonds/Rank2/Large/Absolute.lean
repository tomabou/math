import Rank2.Large.Order
import Rank2.Large.CompileClaims

/-! Restrict translated tests to the allowed support. Encode all their offsets in absolute coordinates. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}
  {J' : Type} [Fintype J'] [Online.Address J'] [DecidableEq J'] {T : Instance m I J' K}
  {E : Matrix a.F I K} {x y t' : Fin m → K}
  {N w H : ℕ} {k : Scheme N w H G}
  {V : Wire} {ξ : V K}


namespace Absolute

abbrev Input (m : ℕ) := Both (Point m) (Merge.Base m 2)

def shift (m : ℕ) : Code (Input m) (Point m) :=
  .tab fun i => .op .add (.atIdx .fst i) (.atIdx (.seq .snd .fst) i)

def restrict (W : Finset (Fin m)) : Code (Input m) (Mat (Line m) (Line m)) :=
  .keep (PutMask.buildSet W) (matrix fun i j =>
    .cond (.atIdx .snd j.1) (Code.get (.seq .fst (.seq .snd .snd)) i j) (.lit false))

def code (W : Finset (Fin m)) := Code.pair (shift m) (restrict W)

def work (m : ℕ) := m*7 + (m*6 + matCost (m*2) (m*2) 7)
def bound (h : ℕ) := h+h+3

variable {A : Merge.Base m 2 K}

theorem shift_ok (ha : Merge.Bounded g h A) (ht : Stage.Bounded g h t) :
    Meets ((shift m).run (height g) (t,A)) (t + A.1) (m*7) (bound h) := by
  have h₁ : Meets ((Code.fst : Code (Input m) _).run (height g) (t,A)) t 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets (((Code.snd.seq .fst) : Code (Input m) _).run (height g) (t,A)) A.1 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  refine (Code.tab_meets (w := 5) (b := bound h) ?_).weaken (by simp) le_rfl
  intro i
  exact Code.op_meets .add (atIdx_meets i h₁) (atIdx_meets i h₂)
    (Nat.zero_le _) (Nat.zero_le _) (height_add (ht i) (ha.1 i))

theorem restrict_ok (ha : Merge.Bounded g h A) (t : Fin m → K) (W : Finset (Fin m)) :
    Expr g (restrict W) (t,A) (Matrix.of A.2 * proj K W)
      (m*6 + matCost (m*2) (m*2) 7) (bound h) := by
  let v : Both (Input m) (Mask m) K := ((t,A),PutMask.bits W)
  have hr : Reads g (Code.seq .fst (.seq .snd .snd) : Code (Both (Input m) (Mask m)) _)
      v (Matrix.of A.2) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hm : Meets ((Code.snd : Code (Both (Input m) (Mask m)) _).run (height g) v)
      (PutMask.bits W) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hs := PutMask.buildSet_ok W (height g) (W := Input m) (t,A)
  rw [Fintype.card_fin] at hs
  constructor
  · rw [← line_size]
    refine (Code.keep_meets hs (w' := matCost _ _ 7) (b' := bound h)
      (matrix_meets ?_)).weaken le_rfl (by omega)
    intro i j
    have hp := PutMask.read_ok hm j.1
    rw [mul_proj]
    by_cases he : j.1 ∈ W
    · rw [ite_eq_left he]
      exact (Code.cond_meets (hp.yes he) (get_meets i j hr)).weaken le_rfl (Nat.zero_le _)
    · rw [ite_eq_right he]
      exact (Code.cond_meets (hp.no he) (Forest.Gives.zero g v).meets).weaken
        (by decide) (by unfold bound;omega)
  · intro i j
    rw [mul_proj]
    split
    · exact (ha.2 i j).trans (by unfold bound; omega)
    · exact (height_zero g).trans (by unfold bound; omega)

theorem code_ok (ha : Merge.Bounded g h A) (ht : Stage.Bounded g h t)
    (W : Finset (Fin m)) :
    Merge.Bounded g (bound h) (translate W t A) ∧
    Meets ((code W).run (height g) (t,A)) (translate W t A) (work m) (bound h) := by
  have hr := restrict_ok ha t W
  exact ⟨⟨fun i => height_add (ht i) (ha.1 i),hr.2⟩,
    (pair_meets (shift_ok ha ht) hr.1).weaken le_rfl (max_le le_rfl le_rfl)⟩

def applyAt (W : Finset (Fin m)) (p : Code V (Merge.Base m 2)) :
    Code (Both (Point m) V) (Merge.Base m 2) :=
  (Code.pair .fst (.seq .snd p)).seq (code W)

theorem at_ok {p : Code V (Merge.Base m 2)} (hc : Requests.Computed g m w h p ξ A)
    (ht : Stage.Bounded g h t) (W : Finset (Fin m)) :
    Merge.Bounded g (bound h) (translate W t A) ∧
    Meets ((applyAt W p).run (height g) (t,ξ)) (translate W t A)
      (Requests.work m w + work m) (bound h) := by
  obtain ⟨hb,hy⟩ := code_ok hc.data ht W
  have ht' : Meets ((Code.fst : Code (Both (Point m) V) _).run (height g) (t,ξ)) t 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hξ : Meets ((Code.snd : Code (Both (Point m) V) _).run (height g) (t,ξ)) ξ 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨hb,(Code.seq_meets (pair_meets ht' (Code.seq_meets hξ hc.run)) hy).weaken
    (by omega) (by unfold bound; omega)⟩

end Absolute
end Rank2.Large.Batch
