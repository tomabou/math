import Rank2.PivotLocal.Refresh
import Rank2.PivotLocal.Extent

/-! The actual numerical state consists of the point, the alphabet, and the three transfer matrices. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {d n p m s f w H H' G b h k v a t : ℕ}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {v₀ : Data n p m K}
  {z : Fin d → K} {x y x' : Fin m → K} {D D' : Scene n p m K}
  {P : ℕ[X]} {c : Rig s f w H G H'} {q : Local.Improve.Step d n p m}

abbrev Board (d n p m : ℕ) := Both (Point d) (Both (Point m) (Original m (Fin n) (Fin p)))
abbrev Pair (d n p m : ℕ) := Both (Board d n p m) (Both Flag (Point m))

namespace Board

def query (d n p m : ℕ) : Code (Board d n p m) (Local.Improve.Data d n p m) :=
  .pair .fst (.seq .snd .snd)

def nextPoint (d n p m : ℕ) : Code (Pair d n p m) (Point m) :=
  .tab fun i => .op .add (.atIdx (.seq .fst (.seq .snd .fst)) i)
    (.atIdx (.seq .snd .snd) i)

def panel (d n p m : ℕ) :
    Code (Pair d n p m) (Large.Batch.Tuning.Input m (Fin n) (Fin p)) :=
  .pair (.seq .fst (.seq .snd .snd)) (.seq .snd .snd)

def increment (c : Rig s f w H G H') (d m : ℕ)
    (hi : Fintype.card (Fin n) ≤ s*s) (hj : Fintype.card (Fin p) ≤ s*s) :
    Code (Pair d n p m) (Board d n p m) :=
  .pair (.seq .fst .fst) (.pair (nextPoint d n p m)
    ((panel d n p m).seq (c.refresh m hi hj)))

theorem next_ok (z : Fin d → K) (D : Scene n p m K) (hx : Stage.Bounded g h x)
    (hy : Stage.Bounded g b y) :
    Meets ((nextPoint d n p m).run (height g) ((z,x,D.data),true,y)) (x+y)
      (m*7) (h+b+3) := by
  let ξ : Pair d n p m K := ((z,x,D.data),true,y)
  have hx' : Meets ((Code.fst.seq (.seq .snd .fst) : Code (Pair d n p m) _).run (height g) ξ)
      x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hy' : Meets ((Code.snd.seq .snd : Code (Pair d n p m) _).run (height g) ξ)
      y 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine (Code.tab_meets (w := 5) (b := h+b+3) ?_).weaken (by simp) le_rfl
  intro i
  exact op_meets .add (atIdx_meets i hx') (atIdx_meets i hy')
    (Nat.zero_le _) (Nat.zero_le _) (height_add (hx i) (hy i))

omit [DecidableEq K] in
theorem grid (hz : Stage.Alphabet g b z) (hb : 2 ≤ b)
    (hy : ∀ i, y i = 0 ∨ y i ∈ Set.range z) : Stage.Bounded g b y := by
  intro i
  rcases hy i with hy|⟨j,hj⟩
  · rw [hy]; exact (height_zero g).trans hb
  · rw [← hj]; exact hz.2 j

theorem increment_ok (c : Rig s f w H G H') (z : Fin d → K)
    (hi : Fintype.card (Fin n) ≤ s*s) (hj : Fintype.card (Fin p) ≤ s*s)
    (hm : Fintype.card (Line m) ≤ s*s)
    (hs : State v₀ x D) (hd : D.Small g a) (hx : Stage.Bounded g h x)
    (hy : Stage.Bounded g b y) (hb : 2 ≤ b) (ha : b ≤ a)
    (hw : (footprint y).card ≤ s) (hr : progress D y) :
    ∃ D', State v₀ (x+y) D' ∧ score v₀ x < score v₀ (x+y) ∧
      Meets ((increment c d m hi hj).run (height g) ((z,x,D.data),true,y)) (z,x+y,D'.data)
        (228*w) (h+b+3 + Rig.peak s f H G H' a) := by
  obtain ⟨e,Q,hQ,hq⟩ := c.refresh_ok hd (fun i => (hy i).trans ha)
    (hb.trans ha) hi hj hm hw hr.1
  have h₀ := hs.step hr hQ
  let ξ : Pair d n p m K := ((z,x,D.data),true,y)
  have h₁ : Meets ((Code.fst.seq .fst : Code (Pair d n p m) _).run (height g) ξ)
      z 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((panel d n p m).run (height g) ξ) (D.data,y) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₃ := next_ok z D hx hy
  have hw := c.price hm
  exact ⟨_,h₀.1,h₀.2,(pair_meets h₁ (pair_meets h₃ (seq_meets h₂ hq))).weaken
    (by omega) (by omega)⟩

end Board
end Rank2.PivotLocal
