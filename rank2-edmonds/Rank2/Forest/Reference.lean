import Rank2.Forest.Retain
import Rank2.Forest.Bank
import Rank2.Internal.Cost

/-! A reference is code whose actual execution on the specified
input returns a register, with zero arithmetic and zero peak.
Field and array access charges start on dereferencing. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Code Run Internal

variable {A B D : Wire} {K : Type} [Field K] [DecidableEq K]
    {x : A K} {y : B K} {z : D K} {g : Gauge K} {p : Code A B}
    {q : Code B D} {r : Code A D} {w h : ℕ}

def Ref (g : Gauge K) (p : Code A B) (x : A K) (y : B K) :=
  Meets (p.run (height g) x) y 0 0

namespace Ref

theorem arg (g : Gauge K) (x : A K) : Ref g .arg x x :=
  ⟨rfl,le_rfl,le_rfl⟩

theorem fst (g : Gauge K) (x : A K) (y : B K) :
    Ref g (.fst : Code (Both A B) A) (x,y) x := ⟨rfl,le_rfl,le_rfl⟩

theorem snd (g : Gauge K) (x : A K) (y : B K) :
    Ref g (.snd : Code (Both A B) B) (x,y) y := ⟨rfl,le_rfl,le_rfl⟩

theorem meets (hp : Ref g p x y) : Meets (p.run (height g) x) y 0 0 := hp

theorem pair (hp : Ref g p x y) (hr : Ref g r x z) : Ref g (.pair p r) x (y,z) :=
  pair_meets hp hr

theorem seq (hp : Ref g p x y) (hq : Ref g q y z) : Ref g (.seq p q) x z :=
  seq_meets hp hq

theorem use (hp : Ref g p x y) (hq : Meets (q.run (height g) y) z w h) :
    Meets ((p.seq q).run (height g) x) z w h :=
  (seq_meets hp.meets hq).weaken (zero_add _).le (max_eq_right (Nat.zero_le _)).le

theorem left {p : Code A (Both B D)} {u : Both B D K} (hp : Ref g p x u) :
    Ref g (.seq p .fst) x u.1 := hp.seq (fst _ _ _)

theorem right {p : Code A (Both B D)} {u : Both B D K} (hp : Ref g p x u) :
    Ref g (.seq p .snd) x u.2 := hp.seq (snd _ _ _)

theorem before (hp : Ref g p x y) (z : D K) :
    Ref g (.seq .fst p : Code (Both A D) B) (x,z) y := (fst g x z).seq hp

theorem cost (hp : Ref g p x y) (hy : Low g h B y) : Cost g p x y 0 h :=
  ⟨hp.meets.weaken le_rfl (Nat.zero_le _),hy⟩

theorem direct {I J : Type} [Fintype I] [Fintype J] {b : Code A (Mat I J)}
    {M : Matrix I J K} (hp : Ref g b x M) (hm : Small g h M) :
    Delivers g (Code.get b) x M 4 h :=
  Delivers.read (w := 0) (hp.meets.weaken le_rfl (Nat.zero_le _)) hm

theorem bank {I J : Type} {b : Bank B I J} {M : Matrix I J K}
    (hp : Ref g p x y) (hb : Delivers g b y M w h) :
    Delivers g (Bank.pull p b) x M w h :=
  (hb.pull hp.meets).weaken (zero_add _).le (max_eq_right (Nat.zero_le _)).le

theorem enter {I : Type*} {V : I → Wire} {f : Flow B V} {P : ∀ i, V i K → Prop}
    (hp : Ref g p x y) (hf : Arrives g f y P w h) :
    Arrives g (Flow.after p f) x P w h :=
  (Arrives.after hp.meets hf).weaken (zero_add _).le (max_eq_right (Nat.zero_le _)).le

theorem route {I : Type*} {V : I → Wire} {f : Flow B V} {P : ∀ i, V i K → ℕ → Prop}
    (hp : Ref g p x y) (hf : Flows g f y P h) :
    Flows g (Flow.after p f) x P h := by
  refine (Flows.after hp.meets ?_).weaken (max_eq_right (Nat.zero_le _)).le
  simpa only [zero_add] using hf

end Ref
end Rank2.Forest.Epoch
