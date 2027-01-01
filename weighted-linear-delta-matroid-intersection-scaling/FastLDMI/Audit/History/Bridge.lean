import FastLDMI.Audit.History.Optimizer
import FastLDMI.Global.Raw.Store

/-! # Running the same guarded script with either representation -/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Scaling Numeric Numeric.Dispatch Numeric.Entry Global
open Scaling.Driver

variable {m i : ℕ} {K X Y : Type} [Field K] {h : 0 < m}
  {E : ChartEngine m i K X} {F : ChartEngine m i K Y}
  {C : StorageOps m i K X} {D : StorageOps m i K Y}
  {f : X → Y}
  {u z : Stage (Dual.Instance i K) (Dual.Result m i X) i}
  {a : Arg (Dual.Instance i K) i} {r : Fin i → Bool} {t : ℕ}

def lowerStage (f : X → Y) (u : Stage (Dual.Instance i K) (Dual.Result m i X) i) :
    Stage (Dual.Instance i K) (Dual.Result m i Y) i :=
  (u.1,Raw.result f u.2)

variable (g : Raw.Mounts C D E F f)

include g

theorem lowerAdvance (s : advance (Raw.guarded C E h) u z t) :
    advance (Raw.program D F h) (lowerStage f u) (lowerStage f z) t := by
  rcases s with ⟨_,_,_,⟨_,_,_,⟨rfl,rfl⟩,⟨out,_,⟨_,_,q,⟨rfl,rfl⟩,go,rfl⟩,rfl,rfl⟩,rfl⟩,
    ⟨rfl,rfl⟩,rfl⟩
  exact ⟨_,_,_,⟨_,_,_,⟨rfl,rfl⟩,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,g.next go,rfl⟩,rfl,rfl⟩,rfl⟩,
    ⟨rfl,rfl⟩,rfl⟩

theorem lowerLoop (s : digitLoop (Raw.guarded C E h) u z t) :
    digitLoop (Raw.program D F h) (lowerStage f u) (lowerStage f z) t := by
  induction s with
  | stop x done => exact .stop (lowerStage f x) done
  | step go w _ ih => exact .step go (lowerAdvance g w) ih

theorem lowerStart (s : Dual.startTask (Raw.guarded C E h) a u t) :
    Dual.startTask (Raw.program D F h) a (lowerStage f u) t := by
  obtain ⟨v,d,_,start,⟨out,_,⟨arg,a,t,z,go,rfl⟩,rfl,rfl⟩,rfl⟩ := s
  exact ⟨v,d,_,start,⟨_,_,⟨arg,a,t,z,g.first go,rfl⟩,rfl,rfl⟩,rfl⟩

theorem lowerRun (s : optimize (Raw.guarded C E h) a r t) :
    optimize (Raw.program D F h) a r t := by
  obtain ⟨_,_,_,⟨z,_,_,⟨u,_,_,a,b,rfl⟩,⟨rfl,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩ := s
  exact ⟨_,_,_,⟨_,_,_,⟨_,_,_,lowerStart g a,lowerLoop g b,rfl⟩,⟨rfl,rfl⟩,rfl⟩,
    ⟨rfl,rfl⟩,rfl⟩

end FastLDMI.Audit.History
