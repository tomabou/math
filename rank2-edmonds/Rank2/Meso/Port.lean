import Rank2.Meso.Fetch

/-! Assemble the core and both probe columns in the row strip for the requested sites. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

abbrev RowWork (m n p a s : ℕ) := Both (DeskInput m n p a) (Change m n p s)

def sheet (σ : Fin s ↪ Fin m) (n p a : ℕ) :
    Code (RowWork m n p a s) (Mat (Line s) (Palette.East m (Channel p))) :=
  matrix fun i j => match j with
  | .inl l => Code.get (.seq .snd (.seq .snd (.seq .snd .fst))) i l
  | .inr (.inl l) => Code.get (.seq .snd (.seq .snd (.seq .snd .snd))) i l
  | .inr (.inr false) => Code.get (.seq .fst (.seq .snd (.seq .snd .fst))) (Bundle.atLine σ i) ()
  | .inr (.inr true) => Code.get (.seq .fst (.seq .snd (.seq .snd .snd))) (Bundle.atLine σ i) ()

def rowW (m p s : ℕ) := matCost (Fintype.card (Line s))
    (Fintype.card (Palette.East m (Channel p))) 4

theorem sheet_ok (x : Fin m → K) (v u : Probe p K) (g : Gauge K) (A : Held m n p a K)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
    (σ : Fin s ↪ Fin m) :
    Meets ((sheet σ n p a).run (height g) ((A,x,R*v,R*u),packet L C R σ))
      ((Board.place C R v u).rightStrip σ) (rowW m p s) 0 := by
  apply matrix_meets
  rintro i (j|j|(_|_)) <;> exact ⟨rfl,le_rfl,le_rfl⟩

theorem row_bound (hr : Room m n p b d w H) (s : ℕ) : rowW m p s ≤ getW 13 d w s := by
  have hb := hr.mul.toBudget.inflate (unitSteps d s)
  have ht := covers hr.pos (show Fintype.card (Line s) ≤ 8*s by rw [line_size];omega)
  have hu : Fintype.card (Palette.East m (Channel p)) ≤ 8*width m := by
    have := hr.east
    rw [Board.width];unfold width at *;omega
  unfold rowW getW
  rw [Nat.mul_assoc]
  exact area (ht.trans hb.narrow) ((Nat.mul_le_mul ht hu).trans hb.roll.outer) (by decide)

def display (σ : Fin s ↪ Fin m) (q : Fetch m n p a s) :
    Code (DeskInput m n p a) (Strips m s (Channel p)) :=
  Code.keep (.seq .fst q) (.pair (.seq .snd (.seq .snd .fst)) (sheet σ n p a))

theorem display_ok (hr : Room m n p b d w H) {q : Fetch m n p a s}
    (hq : Gets σ q (getW 516 d w s) H) (hA : Base g h A L C R)
    (x : Fin m → K) (v u : Probe p K) :
    Meets ((display σ q).run (height g) (A,x,R*v,R*u)) (strips (Board.place C R v u) σ)
      (getW 529 d w s) (striped m H h) := by
  let z : DeskInput m n p a K := (A,x,R*v,R*u)
  have h₁ : Meets ((Code.fst : Code (DeskInput m n p a) _).run (height g) z) A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ := hq K g h A L C R hA
  have h₃ : Meets ((.seq .snd (.seq .snd .fst) : Code (RowWork m n p a s) _).run
      (height g) (z,packet L C R σ)) ((Board.place C R v u).leftStrip σ) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hw := row_bound hr s
  exact (keep_meets (seq_meets h₁ h₂) (pair_meets h₃ (sheet_ok x v u g A L C R σ))).weaken
    (by unfold getW at *;ring_nf at hw ⊢;omega) (by omega)

end Delay
end Rank2.Meso
