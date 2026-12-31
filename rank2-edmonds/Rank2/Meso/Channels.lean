import Rank2.Meso.Entry

/-! Probe columns are supplied by reference. Regular channel entries are evaluated from the correction registers. -/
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

def base (m n p a : ℕ) : Reader (DeskInput m n p a) (Key m (Channel p) Unit)
  | .core i j => .seq .fst (core m n p a i j)
  | .terminal i (.inl j) => .seq .fst (right m n p a i j)
  | .terminal i (.inr false) => Code.get (.seq .snd (.seq .snd .fst)) i ()
  | .terminal i (.inr true) => Code.get (.seq .snd (.seq .snd .snd)) i ()
  | .frozen _ => .lit false

omit [DecidableEq K] in
theorem probe_bounds (hd : Dense g h L C R) (hx : Stage.Bounded g h x)
    (hv : Small g h (R*v)) (hu : Small g h (R*u)) :
    Measured (Board.place C R v u) x g h := by
  refine ⟨hx,hd.core,?_⟩
  rintro i (j|(_|_))
  · exact hd.right i j
  · exact hv i ()
  · exact hu i ()

theorem base_ok (hA : Base g h A L C R) (hv : Small g h (R*v)) (hu : Small g h (R*u))
    (x : Fin m → K) :
    Supplies g (base m n p a) (A,x,R*v,R*u) (Board.place C R v u).read
      (20*width a) (entryH a h) := by
  let z : DeskInput m n p a K := (A,x,R*v,R*u)
  have h₁ : Meets ((Code.fst : Code (DeskInput m n p a) _).run (height g) z) A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Reads g (.seq .snd (.seq .snd .fst)) z (R*v) 0 h :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  have h₃ : Reads g (.seq .snd (.seq .snd .snd)) z (R*u) 0 h :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  rintro (⟨i,j⟩|⟨i,j|(_|_)⟩|k)
  · exact (Gives.seq h₁ (core_ok hA i j)).weaken (by omega) (by omega)
  · exact (Gives.seq h₁ (right_ok hA i j)).weaken (by omega) (by omega)
  · exact (Delivers.read h₂ hv i ()).weaken (by unfold width;omega) (by unfold entryH;omega)
  · exact (Delivers.read h₃ hu i ()).weaken (by unfold width;omega) (by unfold entryH;omega)
  · exact (Gives.zero g z).weaken (by unfold width;omega) (by unfold entryH;omega)

end Delay
end Rank2.Meso
