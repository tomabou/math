import Rank2.Forest.QueuePlan

/-! Feed the actual returned list to the charged flag loop. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Inner
open Internal Circuit Component Bundle Screening Polynomial

variable {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {a : A K} {m p d w c h : ℕ} {cost : ℕ → ℕ} {C : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x : Fin m → K} {z : Fin d → K}
    {q : Depot A m (Channel p) Unit} {Z : Code A (Point d)}
    {r : Catalogue d m} {D ε : ℝ} {P : ℕ[X]} {Y : Memory m p}
    {U : Finset Y.nodes} {l : List Y.nodes} {single : Bool}
    {E : Boxes A m} {pay : ℕ → ℕ}

def orderedAsk (single : Bool) (Z : Code A (Point d)) (q : Depot A m (Channel p) Unit)
    (r : Catalogue d m) (Y : Memory m p) (l : List Y.nodes) (E : Boxes A m) :=
  walk single (fun i => test Z q.base (Y.forest.tree i) (points_cover _) (E (Y.forest.set i))
    (r _ (Charge.count_le _)).tell) l

theorem orderedAsked (hr : Uniform r D ε P) (hq : Delayed g q a (Board.place C R v u) x w h cost)
    (hz : Meets (Z.run (height g) a) z 0 0) (hg : Stage.Alphabet g c z)
    (hs : ∀ i, Bridge.Safe (Y.forest.tree i) C (R*v)) (he : Boxed g E a C pay h)
    (hl : QueueOrder.Ready Y U l) :
    Flows g (orderedAsk single Z q r Y l E) a
      (Answer single (size Y.forest) (askFee Y.forest D ε w pay) (label Y.forest C (R*v)) U a)
      (P.eval (c+h+d+m)) := by
  rw [←hl.1]
  apply walked hl.2.1 hl.2.2
  intro i _
  have hk := Charge.count_le (Y.forest.set i)
  obtain ⟨n,Q,hQ,hn,hH⟩ := (hr _ hk).query w (pay (size Y.forest i)) c h
  obtain ⟨e,hb,hf⟩ := decision (points_cover _) hq.base hz hg (he _) (hs i) hQ
  exact ⟨e,_,hb.weaken le_rfl (hH.trans (eval_mono P (by omega))),hn,hf⟩

end Inner
end Rank2.Forest
