import FastLDMI.TS2.Ordinary.Solve
import FastLDMI.Global.Finder.Saturated
import FastLDMI.TS2.Clock.Run

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Physical

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

variable {mode : Bool} {s : Slots U}

def Solved (mode : Bool) (P : Input V K) (C : V → Prop) (h : V) (q : V → ℤ)
    (L : Matrix V V K) (X : Info V K) :=
  if mode then Glue.Done P C h q L X else Genuine.Done P C h q L X

theorem Solved.off (z : Solved mode P C h q L X) : Contained C X := by
  cases mode
  · exact Genuine.Done.supported z
  exact Glue.Done.supported z

theorem Solved.board (z : Solved mode P C h q L X)
    (t : Span C e) (w : e k = h) : Board k (X.read e) := by
  cases mode
  · exact (Genuine.Done.correct z t k w).toBoard
  exact (Glue.Done.correct z t k w).choose

def Ready (mode : Bool) (P : Input V K) (C : V → Prop) (x : Bed V K)
    (L : Matrix V V K) (X : Info V K) :=
  ∀ i, C i → Solved mode P (region C x.m (x.m i)) (x.m i) x.q L X

theorem frame_eq {t : Slots U} (a : Frame X x e s) (b : Frame X x e t)
    (v : Span C e) : s = t := by
  have h : s.hub = t.hub := funext fun i => v.inj ((a.hub i).trans (b.hub i).symm)
  have l := a.height.trans b.height.symm
  have f := a.usable.trans b.usable.symm
  cases s;cases t;congr

theorem Ready.total (d : Ready mode P C x L X) (a : Branch P C h q M l φ x L)
    (v : Span C e) (m : e k = h) (p : Alt P.mat) (n : Honest P)
    (f : Frame X x e s) : s.Total (X.contact x e) (X.probe x e k φ) := by
  obtain ⟨u,z⟩ := a.low.heads v
  cases mode
  · change Genuine.Open P C x L X at d
    rw [frame_eq f (d.frame a.low v z) v]
    exact Ordinary.usable d a v m z p n
  change Glue.Open P C x L X at d
  rw [frame_eq f (d.frame a.low v z) v]
  have y := complete_source a v m z (shelf:=d.family a.low v z) p n (d.sound a.low v z)
  rw [d.rows a.low v z] at y
  exact y

end Physical

end
end FastLDMI.TS2
