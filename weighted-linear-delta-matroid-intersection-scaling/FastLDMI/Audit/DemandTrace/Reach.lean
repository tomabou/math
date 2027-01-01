import FastLDMI.Audit.DemandTrace.Entry
import FastLDMI.Audit.Calls.Platter

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Global.Finder Arbor Polar Bundle Arms Scaling Platter Finset Small
noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 350000
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {F : Chart T I K} {X : Store (Axes T I) K}
    {L : Square T I K} {Y₀ : Badge.Info (Axes T I) K}
    {z : Axes T I → Spoke.Cell (Axes T I) K}
    {N M R γ b c t n f g w m : ℕ} {ε C : ℝ}
    {d : Platter.Plan ε (Axes T I) K} {h : Compressed.Catalog}
    {tt : Axis T} {ii : Axis I}

open Blocking.Tree

def built {p : ℕ} (r : Global.Cache.Rig T I K p) (d : Platter.Plan ε (Axes T I) K)
    (tt : Axis T) (ii : Axis I) (u : Compressed.Uniform h C ε) (n : ℕ) :=
  make r (Platter.Concrete.erase d) tt ii (Platter.Concrete.functional u) n

/-- Re-establish an execution for the exact ordinary-call operands
on a valid physical view, including the recovered writer array. -/
theorem query_paid {p : ℕ} (rig : Global.Cache.Rig T I K p)
    (u : Compressed.Uniform h C ε) (tt : Axis T) (ii : Axis I)
    (a : Surface (plant F) All X.toBed L) (alt : Alt F.mat)
    (r : Matched F X.q) (strict : ∀ e, F.tight ∅ e → e = ∅)
    {v : View T I K} (l : Formed d (plant F) X L Y₀ γ g v)
    (ok : Platter.Fits T I n m g w) (use : permits d n g X.m) :
    Paid (built rig d tt ii u n) v F.live g := by
  obtain ⟨y,⟨Y,b⟩,rfl⟩ := l
  let s := b.visible.shelf a
  have q : Root s univ := ⟨alt,r,strict,b.visible.exact a⟩
  have off (i j) (k : s.slots.hub i = s.slots.hub j) : dense s i j = 0 := by
    unfold dense s
    rw [b.visible.rows a]
    exact b.visible.off a k
  have sh := shape b.visible a b.ordered
    (show d.high g X.m ⊆ sons univ X.m from filter_subset ..)
  obtain ⟨j,D,k,f,j₀⟩ := uniform u tt d.axis q ok sh (use rfl b.visible a b.ordered) off
  have e := extract_ok d.axis b.visible a b.marks (allowed q j₀)
  have valid := Calls.query_concrete u tt ii d.axis j₀ f e
  have sq : dense s = board X.toBed Y := by
    unfold dense s
    rw [b.visible.rows a];rfl
  rw [b.height,b.table,← sq,← b.visible.slots a]
  exact valid.paid

theorem search_paid {p : ℕ} (rig : Global.Cache.Rig T I K p)
    (u : Compressed.Uniform h C ε) (tt : Axis T) (ii : Axis I)
    (s : Platter.Scene d M γ f t c g w (plant F) X L Y₀ z) (alt : Alt F.mat)
    (r : Matched F X.q) (strict : ∀ e, F.tight ∅ e → e = ∅)
    (ok : Platter.Fits T I n m g w) (use : permits d n g X.m) :
    let a := built rig d tt ii u n
    Paid a (viewAt a X (physical (plant F) Y₀) z g).val F.live g := by
  dsimp only
  unfold viewAt
  rw [(Platter.opposite_ok _).1]
  exact query_paid rig u tt ii s.forest.toSurface alt r strict (form_ok s).1 ok use

end
end FastLDMI.Audit.DemandTrace
