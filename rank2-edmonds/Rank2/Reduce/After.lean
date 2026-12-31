import Rank2.Reduce.Held

/-! Decoding after stationarity. The selected basis and the charged
projection, inversion and elimination all refer to that same execution. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open Forest Internal Code Elim
namespace Square
variable {h t r G N b₀ : ℕ} {g : Gauge K} [DecidableEq K]
    {Y Y' : Memory m p} {H L : ℕ[X]} {R R' : EntryTable m p K}
    {u₀ u' : Probe p K} {C' : Mid m K} {z : Fin d → K}
variable {f : Frame m p} {a : Fast.Labels d (2*m)} {j : Station.Project m p}
  {l uW : ℕ} {P₀ : ℕ[X]} {A₀ A₁ : Wire}

open Large Large.Flow

abbrev Waiting (d m p : ℕ) := Both (Both (Point d) (Full m)) (Station.Chart m p)

def readback (j : Station.Project m p) (d : ℕ) : Code (Waiting d m p) (Ask d m) :=
  .pair (.seq .fst .fst)
    (.pair (.pair (.seq .fst .snd) (.seq .snd (.seq .snd (.seq .snd .fst)))) (.seq .snd j))

def retain (d m p : ℕ) : Code (Both (Waiting d m p) (Flat.Weights m)) (Answer m p) :=
  .pair (.seq .fst (.seq .snd (.seq .snd .snd))) .snd

def after (f : Frame m p) (a : Fast.Labels d (2*m)) (j : Station.Project m p) :
    Flow (Waiting d m p) (Answer m p) (Route m) :=
  let f₀ := (exec (readback j d) ()).bind fun _ => report f.toKit a
  f₀.keep.bind fun u => exec (retain d m p) u

def endW (m w t l : ℕ) := l+(26*w+Keys.fee m (2*m) t)

theorem Safe.after (hf : Safe f w G) (ha : Fast.LabelsOK a t H)
    (hj : Station.Projects Y' j l L) (hz : Stage.Alphabet g h z)
    (hb : Small g h B) (hr : Small g h R) (ho : Held g h Y B R x u₀)
    (hs : Station.Result Y Y' g h (layer m G h) (atB B x) (atR B R x) x C' R' y u') :
    ∃ F : Flat m K, Answered g h (afterH L H m p G h) Y Y' B R y u' F ∧
      Holds (Square.after f a j) (height g) ((z,B),C',R',y,u') ((y,u'),F.wt)
        F.toRoute (endW m w t l) (afterH L H m p G h) := by
  obtain ⟨rfl,rfl,ho'⟩ := ho.next hs
  have hc := (hf.restart hz hb hr ho').1
  obtain ⟨hq,hq'⟩ := hj K g _ _ _ y _ hc.left.low hc.right.left.low
    hc.right.right.right.low hs.fixed
  let Q := Y'.forest.Q (atB B y) (atR B R y*u')
  let D := inputH L m p G h
  have he : h ≤ D := Nat.le_add_right ..
  have h₁ : Stage.Alphabet g D z := ⟨hz.1,fun i => (hz.2 i).trans he⟩
  have h₂ : Stage.Bounded g D y := fun i => (ho'.center i).trans he
  obtain ⟨F,hF,heq,hh,hrep⟩ := hf.toGood.report ha h₁ (hb.mono he) h₂ (of_regular ho'.valid)
    (hq'.mono (show _ ≤ D from Nat.le_add_left ..)) hs.fixed.test
  let inp : Waiting d m p K := ((z,B),atB B y,atR B R y,y,u')
  have hu : Meets ((readback j d).run (height g) inp) (z,(B,y),Q) l D := by
    have hu₀ := show Meets (j.run (height g) (atB B y,atR B R y,y,u')) Q l D from
      Meets.weaken hq le_rfl (Nat.le_add_left ..)
    refine ⟨?_,?_,?_⟩
    · simp only [readback,inp,Code.run,Run.bind,Run.pure,hu₀.1]
    · simpa [readback,inp,Code.run,Run.bind,Run.pure] using hu₀.2.1
    · simpa [readback,inp,Code.run,Run.bind,Run.pure] using hu₀.2.2
  have hv : Meets ((retain d m p).run (height g) (inp,F.wt)) ((y,u'),F.wt) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hf₀ := (exec_spec hu ()).bind (f:=fun _ => report f.toKit a) hrep
  refine ⟨F,⟨ho',hs.decreases,hF,heq,fun i => (hh i).trans (Nat.le_add_left ..)⟩,
    (hf₀.keep.bind (f:=fun u => exec (retain d m p) u) (exec_spec hv F.toRoute)).weaken
      (by unfold endW; omega) ?_⟩
  unfold afterH D
  omega
end Square
end Rank2.Local
