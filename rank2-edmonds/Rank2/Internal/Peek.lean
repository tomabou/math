import Rank2.Internal.Cost

/-! Projection paths. Following projections alone never allocates
a field element. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Run Code

variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A B D : Wire} {x : A K} {h : ℕ}

def Peek (g : Gauge K) (p : Code A B) (x : A K) (y : B K) : Prop :=
  Meets (p.run (height g) x) y 0 0

namespace Peek

theorem arg (g : Gauge K) (x : A K) : Peek g .arg x x := ⟨rfl,le_rfl,le_rfl⟩

theorem fst (g : Gauge K) (x : A K) (y : B K) : Peek g (.fst : Code (Both A B) _) (x,y) x :=
  ⟨rfl,le_rfl,le_rfl⟩

theorem snd (g : Gauge K) (x : A K) (y : B K) : Peek g (.snd : Code (Both A B) _) (x,y) y :=
  ⟨rfl,le_rfl,le_rfl⟩

theorem left {p : Code A (Both B D)} {y : Both B D K}
    (hp : Peek g p x y) : Peek g (p.seq .fst) x y.1 :=
  seq_meets hp (fst (A := B) (B := D) g y.1 y.2)

theorem right {p : Code A (Both B D)} {y : Both B D K}
    (hp : Peek g p x y) : Peek g (p.seq .snd) x y.2 :=
  seq_meets hp (snd (A := B) (B := D) g y.1 y.2)

theorem cost {p : Code A B} {y : B K} (hp : Peek g p x y)
    (hy : Low g h B y) : Cost g p x y 0 h :=
  ⟨Run.Meets.weaken hp le_rfl (Nat.zero_le _),hy⟩

end Peek
end Rank2.Internal
