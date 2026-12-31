import Rank2.OnlineStart.Slots

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineStart
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Circuit UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {Y : Memory m p} {D : Support m}
    {r : Road m} {l : Layout Y} {o : Queue.Ref Y}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {L : Bank A (Fin n) (Line m)} {Z : Bank A (Line m) (Fin p)}
    {x : Activation.Spots m p} {X : Pointers Y.forest.active p}

open UniformDense (fill fill_same)

section
variable [Field K] [DecidableEq K] (l : Layout Y) (s : Tasks Y X Z c b)
    (h : K → ℕ) (y : Storage A K) {a₀ : A K}

theorem visit_ok (hx : Rep N A y a₀) {i : Y.nodes} (o : Queue.Ref Y)
    (hi : o.idx = i) (z : Valid (Y.forest.set i) p)
    (hz : z.val = ((s o).run h y).val.val) :
    Names N c (b+1) h (Y.resetAt Z X i) a₀ (unpack z)
      (⟨((s o).run h y).val.val,((s o).run h y).work+512,((s o).run h y).peak⟩ :
        Run (Option (UniformForest.Receipt m p))) := by
  subst i
  have he : z = ((s o).run h y).val := Subtype.ext hz
  rw [he]
  obtain ⟨w,ht,hc⟩ := (s o).ok h hx
  exact ⟨_,ht,hc.charge (by decide)⟩

theorem checked (hx : Rep N A y a₀) (i : Y.nodes) :
    Names N c (b+1) h (Y.resetAt Z X i) a₀ (values (sweep l s h y).val i)
      (visit l s h y (atRoot Y i)) := by
  rw [visit,dite_eq_left (l.here i)]
  refine visit_ok s h y hx _ (l.taken i) ((sweep l s h y).val.atJob i) ?_
  change (fill (visit l s h y)).val.get (atRoot Y i) = _
  rw [Measure.value,visit,dite_eq_left (l.here i)]

theorem all_ok (hx : Rep N A y a₀) :
    Names N c (m*(b+1+1)+1) h (Flow.collect (Y.resetAt Z X)) a₀
      (values (sweep l s h y).val) (sweep l s h y) := by
  have hu : Names.Idle (Reader.positions Y) (visit l s h y) := by
    intro j hj
    rw [idle l s h y j hj]
    exact ⟨show 48 ≤ 1024 by decide,rfl⟩
  choose w hw hp using checked l s h y hx
  exact ⟨_,by rw [show (sweep l s h y).peak = _ from hu.peak];exact Trace.collect hw,hu.paid hp⟩

end

@[macro_inline] def all (l : Layout Y) (s : Tasks Y X Z c b) :
    Marks (Flow.collect (Y.resetAt Z X)) values c (m*(b+1+1)+1) where
  run h y := sweep l s h y
  ok h _ _ hx := all_ok l s h _ hx
  same h g y := sweep_same l s h y g

end Rank2.OnlineStart

