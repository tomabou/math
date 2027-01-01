import FastLDMI.Leap.Reach

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

theorem High.lift (z : Scene P C x L) (v : High C x p f h) (s : 0 < u) :
    Meter.Lift C x (soar C x h f u) u := by
  intro i r j c
  obtain ⟨l,g,b,a,w⟩ := v.old
  have y := Prune.fixedNode z.forest (z.forest.fixed h trivial)
  rw [w] at y
  cases y with
  | fork t kids =>
    rw [soar,joint_trim]
    simp only [joint,raised,(v.iff z i).mpr r,(v.iff z j).mpr c,↓reduceIte,
      lengthen,w,Grove.prolong,depth]
    have := t.positive
    omega

variable {D : Store V K} {g : V → K} {X : Matrix V V K}

theorem high (m : Raise P Q (inside C)) (u : Forest P (inside C) D M)
    (b : Branch P (inside C) h q L l g D.toBed M)
    (z : Scene Q C x X) (r : Ready C x p f h) : High C x p f h := by
  refine ⟨r,b.center,?_⟩
  have a := z.trim.stored h b.center
  obtain ⟨i,y,w⟩ := b.split
  have k : region (inside C) x.m (x.m h) i := ⟨y,r.1 _ y _ b.center⟩
  have d : region (inside C) x.m (x.m h) h := ⟨b.center,rfl⟩
  cases e : x.nodes (x.m h) with
  | point =>
    rw [e] at a
    cases a with
    | point v =>
      exact (w (congrArg _ (((v.singleton i).mp k).trans ((v.singleton h).mp d).symm))).elim
  | pair R J =>
    rw [e] at a
    cases a with
    | pair v =>
      have o (j : V) (n : region (inside C) x.m (x.m h) j) :
          D.m j = D.m (x.m h) := by
        rcases (v.two j).mp n with rfl|rfl
        · rfl
        rw [m.same]
        exact u.same (z.internal b.center)
      exact (w ((o i k).trans (o h d).symm)).elim
  | fork l f b a => exact ⟨l,f,b,a,rfl⟩


end
end FastLDMI.Leap
