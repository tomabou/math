import Rank2.Forest.Label
import Rank2.Forest.Retain

/-! Independent searches from one temporary auxiliary table,
dropping that table on the way to the next continuation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run

variable {A B : Wire} {I J K : Type} [Field K] [DecidableEq K] {V : I → Wire}
    {g : Gauge K} {a : A K} {w v b h : ℕ} {P : I → Prop} {p : Code A B}
    {x : B K} {f : Select (Both A B) I}

def Flow.aux (p : Code A B) (f : Select (Both A B) I) : Select A I :=
  .keep p (f.bind fun i => .send i .fst)

theorem Selects.aux (hp : Meets (p.run (height g) a) x w h)
    (hf : Selects g f (a,x) P v b) :
    Selects g (Flow.aux p f) a P (w+v) (max h b) := by
  refine Arrives.keep hp ?_
  refine (Arrives.bind (v := 0) (b := 0) hf ?_).weaken (by omega) (by omega)
  rintro i _ ⟨hi,rfl⟩
  exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨hi,rfl⟩

def Flow.mute (f : Flow A V) : Select A I :=
  f.retain.bind fun i => .send i .fst

theorem Arrives.mute {f : Flow A V} {Q : ∀ i, V i K → Prop}
    (hf : Arrives g f a Q w h) (hp : ∀ i y, Q i y → P i) :
    Selects g f.mute a P w h := by
  refine (Arrives.bind (v := 0) (b := 0) hf.retain ?_).weaken (by omega) (by omega)
  rintro i ⟨a',y⟩ ⟨ha,hi⟩
  exact Arrives.send ⟨ha,le_rfl,le_rfl⟩ ⟨hp i y hi,rfl⟩

end Rank2.Forest
