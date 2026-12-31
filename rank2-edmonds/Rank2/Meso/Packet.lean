import Rank2.Meso.Fetch

/-! Attach the compact displacement to the freshly requested strips and return the two corrected factors together with the unmodified rows. -/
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

abbrev Work (m n p a s : ℕ) := Both (Trial m n p a) (Change m n p s)

def source (σ : Fin s ↪ Fin m) (n p a : ℕ) : Code (Work m n p a s) (Point s) :=
  .tab fun i => .sub (.atIdx (.seq .fst (.seq .snd .snd)) (σ i))
    (.atIdx (.seq .fst (.seq .snd .fst)) (σ i))

theorem source_ok (σ : Fin s ↪ Fin m) (A : Held m n p a K) (F : Change m n p s K)
    (hx : Stage.Bounded g h x) (hy : Stage.Bounded g h y) :
    Meets ((source σ n p a).run (height g) ((A,x,y),F)) ((y-x) ∘ σ)
      (s*7) (h+h+3) := by
  let z : Work m n p a s K := ((A,x,y),F)
  have h₁ : Cost g (.seq .fst (.seq .snd .fst) : Code (Work m n p a s) (Point m)) z x 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hx⟩
  have h₂ : Cost g (.seq .fst (.seq .snd .snd) : Code (Work m n p a s) (Point m)) z y 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hy⟩
  have ht := Cost.table (fun i => (h₂.get (σ i)).sub (h₁.get (σ i)))
  rw [Fintype.card_fin] at ht
  exact ht.run

def prep (σ : Fin s ↪ Fin m) (n p a : ℕ) :
    Code (Work m n p a s) (Input m n p s) :=
  .pair (source σ n p a) (.pair (.seq .snd .fst)
    (.pair (.seq .snd (.seq .snd .fst)) (.seq .snd (.seq .snd (.seq .snd .snd)))))

theorem prep_ok (σ : Fin s ↪ Fin m) (A : Held m n p a K) (F : Change m n p s K)
    (hx : Stage.Bounded g h x) (hy : Stage.Bounded g h y) :
    Meets ((prep σ n p a).run (height g) ((A,x,y),F))
      (((y-x) ∘ σ),F.1,F.2.1,F.2.2.2) (s*7) (h+h+3) := by
  let z : Work m n p a s K := ((A,x,y),F)
  have hv : Meets ((.pair (.seq .snd .fst) (.pair (.seq .snd (.seq .snd .fst))
      (.seq .snd (.seq .snd (.seq .snd .snd)))) : Code (Work m n p a s)
      (Both (Mat (Fin n) (Line s)) (Both (Mat (Line m) (Line s)) (Mat (Line s) (Fin p))))).run
      (height g) z) (F.1,F.2.1,F.2.2.2) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact (pair_meets (source_ok σ A F hx hy) hv).weaken (by omega) (by omega)

def finish (m n p a s : ℕ) :
    Code (Both (Work m n p a s) (Output m n s)) (Both Flag (Change m n p s)) :=
  .pair (.seq .snd .fst) (.pair (.seq .snd (.seq .snd .fst)) (.pair (.seq .snd (.seq .snd .snd))
    (.seq .fst (.seq .snd (.seq .snd .snd)))))

theorem finish_ok (g : Gauge K) (A : Held m n p a K) (x y : Fin m → K)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
    (σ : Fin s ↪ Fin m) (T : Mid s K) (f : Bool) :
    let e := Bundle.atLine σ
    Meets ((finish m n p a s).run (height g) (((A,x,y),packet L C R σ),
      f,L.submatrix id e * T,C.submatrix id e * T)) (f,factors L C R σ T) 0 0 :=
  ⟨rfl,le_rfl,le_rfl⟩

end Delay
end Rank2.Meso
