import FastLDMI.Gate.Plate
import FastLDMI.Platter.Verified

/-! # A finite run on the exposed root

The geometry and the chosen ordering certify this particular invocation
of the compressed routine. The two finite derivations inside Batch.execute
are obtained before passing to the total pulse evaluator.
-/
open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gate
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo Platter
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
set_option maxHeartbeats 360000

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {F : Chart T I K} {X : Store (Axes T I) K}
    {L : Square T I K} {Y₀ : Badge.Info (Axes T I) K}
    {z : Axes T I → Spoke.Cell (Axes T I) K}
    {M γ c t n f g w m : ℕ} {ε C : ℝ}
    {d : Plan ε (Axes T I) K} {h : Compressed.Catalog}

open Blocking.Tree

theorem formed (u : Compressed.Uniform h C ε) (tt : Axis T) (ii : Axis I)
    (z : Surface (plant F) All X.toBed L) (p : Alt F.mat)
    (r : Matched F X.q) (strict : ∀ e, F.tight ∅ e → e = ∅)
    {a : View (Axes T I) K} (l : Formed d (plant F) X L Y₀ γ g a)
    (ok : Fits T I n m g w) (use : permits d n g X.m) :
    ∃ y k, Platter.routine tt ii d.axis h n a.2.1 a.1
      (a.2.1,a.2.2.1,a.2.2.2,F.live,g) y k := by
  obtain ⟨y,⟨Y,v⟩,rfl⟩ := l
  let s := v.visible.shelf z
  have a : Root s univ := ⟨p,r,strict,v.visible.exact z⟩
  have off (i j) (k : s.slots.hub i = s.slots.hub j) : dense s i j = 0 := by
    unfold dense s
    rw [v.visible.rows z]
    exact v.visible.off z k
  have sh := shape v.visible z v.ordered (show d.high g X.m ⊆ sons univ X.m from filter_subset ..)
  obtain ⟨j,D,b,m,j₀⟩ := Platter.uniform u tt d.axis a ok sh (use rfl v.visible z v.ordered) off
  have e := extract_ok d.axis v.visible z v.marks (allowed a j₀)
  have sq : dense s = board X.toBed Y := by
    unfold dense s
    rw [v.visible.rows z]; rfl
  dsimp only
  rw [v.height,v.table,← sq,← v.visible.slots z]
  obtain ⟨k,run,_⟩ := Batch.execute tt ii d.axis _ _ j₀ m e
  exact ⟨_,k,run⟩

theorem search_ready (u : Compressed.Uniform h C ε) (tt : Axis T) (ii : Axis I)
    (s : Scene d M γ f t c g w (plant F) X L Y₀ z) (p : Alt F.mat)
    (r : Matched F X.q) (strict : ∀ e, F.tight ∅ e → e = ∅)
    (ok : Fits T I n m g w) (lim : ℕ) (use : permits d n g X.m) :
    ready (Platter.Concrete.erase d) tt ii h n
      (X,physical (plant F) Y₀,z,F.live,g,lim) := by
  unfold ready
  dsimp only
  rw [Platter.Concrete.form_eq]
  change (let a := (form d (Pulse.tab d.axis Platter.opposite).val X
            (physical (plant F) Y₀) z g).val
          ∃ y k, Platter.routine tt ii d.axis h n a.2.1 a.1
            (a.2.1,a.2.2.1,a.2.2.2,F.live,g) y k)
  rw [(Platter.opposite_ok d.axis).1]
  exact formed u tt ii s.forest.toSurface p r strict (form_ok s).1 ok use

end
end FastLDMI.Gate
