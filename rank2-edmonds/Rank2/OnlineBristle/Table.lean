import Rank2.OnlineBristle.Index
import Rank2.OnlineBristle.Admit
import Rank2.UniformForest.Series

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Elim Code Run Forest.Space Forest.Bristle OnlineThin Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

open UniformForest UniformForest.Queue

variable [Fintype I] [Address I] [Listing I] {p : ℕ} {Y : Memory m p}
    {y : Bank A I (Line m)} {e : I → Line m}

def nilChoice (m : ℕ) : Thin.Choice (Line m) := ⟨0,Fin.elim0,fun i => Fin.elim0 i⟩

@[macro_inline] def issue (C : UniformMM.Config) (f : Support m) (e : I → Line m)
    (yes : Bool) (hy : ∀ i j, EC (y i j) c a) (hi : Listing.fee I ≤ 64)
    (hc : basisCost ≤ c) (ha : a+160 ≤ c) :
    Marks (choose C f e y yes) id c 4097 :=
  if h : yes then by
    rw [choose,ite_eq_left h]
    exact localMark C (block f) e hy hi hc ha
  else by
    rw [choose,ite_eq_right h]
    exact Marks.atom (nilChoice m) rfl (by decide)

@[macro_inline] def table (C : UniformMM.Config) (v : Layout Y)
    (k : ℕ) (e : I → Line m) (hy : ∀ i j, EC (y i j) c a)
    (hi : Listing.fee I ≤ 64) (hc : basisCost ≤ c) (ha : a+160 ≤ c) :
    Marks.Pattern A m (Thin.Choice (Line m)) where
  step h x r := (issue C (zone v.physical r) e (admit v k r) hy hi hc ha).run h x
  same h g x r := (issue C (zone v.physical r) e (admit v k r) hy hi hc ha).same h g x

open scoped Classical

theorem serves (C : UniformMM.Config) (v : Layout Y) (k : ℕ) (e : I → Line m)
    (hy : ∀ i j, EC (y i j) c a)
    (hi : Listing.fee I ≤ 64) (hc : basisCost ≤ c) (ha : a+160 ≤ c) :
    (table C v k e hy hi hc ha).Serves ⟨atRoot Y,distinct_roots Y⟩
      (fun i => choose C (Y.forest.set i) e y (decide (i ∈ Ballot.targets Y k))) c 4097 := by
  intro K _ _ N h x x' hx
  constructor
  · intro i
    have he : admit v k (atRoot Y i) = decide (i ∈ Ballot.targets Y k) :=
      Bool.eq_iff_iff.mpr ((at_root v k i).trans decide_eq_true_iff.symm)
    have ht := (issue C (zone v.physical (atRoot Y i)) e (admit v k (atRoot Y i))
      hy hi hc ha).ok h hx
    dsimp only
    rw [← he,← zone_eq v i]
    exact ht
  intro r hr
  change r ∉ Set.range (atRoot Y) at hr
  dsimp only [table]
  rw [idle v k r hr]
  exact ⟨by change 32 ≤ 1024;decide,rfl⟩

noncomputable def indices (Y : Memory m p) (r : Vector (Thin.Choice (Line m)) m) :
    Bristle.Index Y := fun i => r.get (atRoot Y i)

@[macro_inline] def indexFF (C : UniformMM.Config) (v : Layout Y) (k : ℕ) (t : Columns e)
    (hy : ∀ i j, EC (y i j) c a)
    (hi : Listing.fee I ≤ 64) (hc : basisCost ≤ c) (ha : a+160 ≤ c) :
    FF' (indexOn C Y e y (Ballot.targets Y k)) (indices Y) c (4100*(m+1)) := by
  have he : t.value = e := funext t.correct
  rw [← he]
  have h := (table C v k t.value hy hi hc ha).sweep (serves C v k t.value hy hi hc ha)
  exact h.play.mono le_rfl (by omega)

end Rank2.OnlineBristle

