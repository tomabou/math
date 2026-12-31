import Rank2.Forest.Stored
import Rank2.Forest.Hearing

/-!
# Connecting the maintained terminal space to the charged checks
The old and new probe images are both available as short arrays. A
single structural bit per component determines which array to read.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Tracks
open Internal Space
open scoped Classical

variable {m p h : ℕ} {K I : Type} [Field K] [DecidableEq K] [Fintype I]
    [DecidableEq I] {O Y : Memory m p}
    {C C₀ D : Mid m K} {R R₀ W : EntryTable m p K} {u v z : Probe p K}
    {H : Tracks O Y} {S : Finset Y.nodes}
    {T : Journal Y} {P : Draft T}
    {A : Wire} {x : A K} {g : Gauge K}
    {b d : Bank A (Line m) Unit} {M : Matrix I (Fin p) K}
    {e : I → Fin p}

def probes (H : Tracks O Y) (S : Finset Y.nodes) (P : Draft T)
    (b d : Bank A (Line m) Unit) : Draft.Families A P :=
  fun r => if H.reuse S P r then b else d

theorem suitable (hs : Terminals O (H.paid S P) R₀ W M)
    (he : Reduced e M) (hr : Spans M (W-R))
    (ho : O.Original C₀ R₀ u) (hy : Y.Prepared C R v)
    (hw : Y.Compatible D W v) (hp : P.Loyal) (ha : P.Accurate D W z)
    (hm : ∀ i, Y.forest.selected i = true → i ∉ S →
      Similar (Y.forest.tree i) C D (R*v) (W*v))
    (hb : Delivers g b x (W*v) 4 h) (hd : Delivers g d x (W*z) 4 h) :
    P.Suitable g h (H.probes S P b d) x W e := by
  intro r hA
  by_cases hu : H.reuse S P r
  · obtain ⟨i,hn,hi,hc⟩ := intact hu hA
    have hl : Live (Y.forest.set i) (W*v) :=
      fun j hj => hw.live _ (Y.cover.inside _ _ hj)
    refine ⟨v,by rw [probes,ite_eq_left hu]; exact hb,?_,?_⟩
    · rw [←hi]; exact hl
    rw [←hi]
    exact RankPanel.stable he hr (hy.valid.line ⟨i,hc⟩) ((hm i hc hn).symm hl).along
  · exact ⟨z,by rw [probes,ite_eq_right hu]; exact hd,
      fun j hj => ha.live _ (P.legal.graph.partition.inside r j hj),
      RankPanel.spanned he (hs.full ho hp hA hu) _⟩

end Rank2.Forest.Tracks
