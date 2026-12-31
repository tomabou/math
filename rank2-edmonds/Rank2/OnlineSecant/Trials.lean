import Rank2.OnlineSecant.Results
import Rank2.OnlineMicro.Attempt
import Rank2.OnlineMicro.Job

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSecant
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant OnlineAssets OnlinePack
open UniformDense (fill Post fill_ok)
open UniformForest
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
   {G : Node m I} {σ : I ↪ Fin m}

variable [Address I] [Fintype I] {x : Frame m} {D : Halves m}
  {Q R : Desk A m (Channel p) Unit (count G.area)}

open Forest.Micro
variable {q : Circuit.Reader A (Key m J T)}

noncomputable def testList (hd : 15 ≤ d) (Z : Code A (Point d))
    (y : J) (q : Circuit.Reader A (Key m J T)) (e : Link m) (j : Fin m) :=
  Flow.choose (fun u => Micro.attempt hd Z q (Face.request y y u)) (trialList e j)

def trials (e : Link m) (j : Fin m) : Run (List (Face m)) :=
  let l := Side.localSide e e.j j
  let n := OnlinePile.extent l
  .step l (n.work+128*n.val+128)

theorem trials_ok (e : Link m) (j : Fin m) :
    Post (trials e j) 3000000 0 (· = trialList e j) := by
  unfold trials
  refine ⟨Side.localSide_eq ..,?_,le_rfl⟩
  dsimp only [Run.step]
  rw [(OnlinePile.extent_ok _).1,(OnlinePile.extent_ok _).2,Side.localSide_eq]
  have := trialLength e j
  unfold trialList at this
  omega

@[macro_inline] def oneTrial (hd : 15 ≤ d) (z : EC Z c t)
    (y : J) (a : UniformForest.Reader q c t) (e : Link m) (j : Fin m)
    (hc : 65536+4*t ≤ c) :
    FF (testList hd Z y q e j) c 3000003 := by
  have h := trials_ok e j
  refine FF'.charge (trials e j) ⟨h.work,rfl⟩ ?_
  unfold testList
  rw [←h.val]
  exact Search.choose (seekFirst _ (fun u =>
    OnlineMicro.attemptEC hd z a (Side.request y y u) hc) (by omega))

@[macro_inline] def allTrials (hd : 15 ≤ d) (z : EC Z c t)
    (y : Channel p) (a : Station Q c t) (h : Valid x σ G) (j : Fin m)
    (hc : 65536+4*t ≤ c) :
    FF' (Flow.assured (solvers (N:=G) hd Z y Q j)) (Jobs.Batch.val (σ:=σ)) c
      (m*(3000003+1+1+1)+51*m+16) := by
  refine assure (fun i => oneTrial hd z y ⟨a.base,by omega⟩ (x.src.edge i) j hc) h.exact.live ?_
  intro i
  rw [h.exact.edge];rfl

@[macro_inline] def face (u : Jobs.Batch σ (Face m)) (i : Fin m) :=
  (u.data.get i).getD ⟨i,i,i,i,false,false,false,fun _ => 0⟩

omit [Address I] [Fintype I] in
theorem face_eq (u : Jobs.Batch σ (Face m)) (i : I) :
    face u (σ i) = u.val i := by
  unfold face Jobs.Batch.val
  have e (o : Option (Face m)) (v : Face m) (h : o.isSome) : o.getD v = o.get h := by
    cases o
    · contradiction
    · rfl
  exact e _ _ _

end Rank2.OnlineSecant

