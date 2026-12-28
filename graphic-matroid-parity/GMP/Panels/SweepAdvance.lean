import GMP.Panels.SweepPhases

/-!
# Preserving the sweep invariants at a physical pivot
-/

namespace GMP.Panels.Commit.Controller

open GMP.Cost Colors Dispatch Stack

variable {S X R : Type} {n : ℕ} {D : Service S} {G : Controller D X R n}
  {x y : X} {j : Log} {b c : Book} {i k : Fin n} {P : Phase G x}
  {p : (G.physical x).Path G.height} {z : Positions (Fin n)}
  {u v : Front (Fin n)} {m : Board.Footprints P.copies p u}
  {U U' : Finset ℕ} {t t' : Timing}

theorem System.persists (A : System G) {q : Traces n} (step : G.change x q y)
    (i k : Fin n) (live : (G.virtual y).Possible i k) : (G.virtual x).Possible i k := by
  obtain ⟨old,new,p,⟨adv⟩⟩ := A.inherited x q y step
  exact (A.phase x old).copies.equivalent.mpr
    (adv.possible ((A.phase y new).copies.equivalent.mp live))

theorem Next.level (next : Next P y i k j b p z) (Q : Phase G y) :
    (G.catalog y).level = (G.catalog x).level := by
  rw [Q.level,P.level]
  exact Board.Erasure.levels P.copies next.advance Q.copies.toRestriction

theorem Next.after (next : Next P y i k j b p z) (Q : Phase G y)
    (timing : Timing.Present G.scheme G.ranks (G.dates x) U t)
    (now : Timing.Present G.scheme G.ranks (G.dates y) U' t')
    (tied : (G.seed x).Refines u) (acc : (G.virtual x).Accurate u)
    (eff : Changes m b c (barred G.owner G.order G.ranks j b (G.chosen z) t t') v) :
    G.stored y (j.after b (G.chosen z)) c ∧
      (G.seed y).Refines v ∧ (G.virtual y).Accurate v := by
  obtain ⟨logged,permitted,_⟩ := next.transition U t U' t' timing now u tied acc m v c eff
  have erasure : Board.Erasure next.advance m v := by
    refine ⟨eff.tint,?_,next.roots⟩
    intro a
    rw [eff.kept]
    apply and_congr_right
    intro active
    have old := tied.kept a active
    rw [next.survival _ old,permitted _ old]
  have late : (G.seed y).Refines v := by
    constructor
    · intro a ha
      obtain ⟨base,survives,_⟩ := (eff.kept a).mp ha
      exact (permitted a (tied.kept a base)).mpr survives
    · intro a d same
      rw [eff.tint]
      exact tied.same a d (next.common _ _ same)
  refine ⟨logged,late,erasure.accurate acc (P.grouped.coarser tied) Q.copies.toRestriction
    next.old ?_⟩
  intro a b forced l r reach
  obtain ⟨left,right⟩ := next.mate a b forced l r reach
  exact ⟨fun h => tied.same _ _ (left h),fun h => tied.same _ _ (right h)⟩

end GMP.Panels.Commit.Controller
