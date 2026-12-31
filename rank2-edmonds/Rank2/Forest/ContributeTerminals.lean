import Rank2.Forest.UsePanel
import Rank2.Forest.BuilderFlow
import Rank2.Forest.Expansion

/-! Two successive additions to the terminal space.
The first makes activation exact on a thin panel. The second adds
the epoch representatives marked by the contraction proposal. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Terminals
open Matrix Internal Charge Space
open scoped Classical

variable {m p b : ℕ} {I J T K : Type} [Fintype I] [Fintype J] [Fintype T]
    [Field K] {O Y : Memory m p} {H : Tracks O Y}
    {S : Finset Y.nodes} {A : Journal Y} {P : Draft A}
    {R₀ R W : EntryTable m p K} {C : Mid m K} {v : Probe p K}
    {U : Matrix I (Fin p) K} {V : Matrix J (Fin p) K}
    {M : Matrix T (Fin p) K} {e : I → Fin p} {q : Thin.Choice (Fin p)}
    {g : Gauge K}

def seats (H : Tracks O Y) (S : Finset Y.nodes) (P : Draft A) :
    ↥(H.extra S P) → Line m := fun i => O.forest.inPivot i.val

structure Interim (O : Memory m p) (E : Finset O.nodes) (R₀ R W : EntryTable m p K)
    (U : Matrix I (Fin p) K) : Prop where
  kept : Terminals O E R₀ R U
  new : Spans U (W-R)

theorem interim [DecidableEq I] (ht : Terminals O H.banked R₀ R U)
    (hw : Spans M (W-R))
    {V : Matrix (I ⊕ Fin q.1) (Fin p) K} (he : Enlarged g b e U M q V) :
    Interim O H.banked R₀ R W V :=
  ⟨⟨he.kept.trans ht.change,fun i hi => he.kept.trans (ht.saved i hi)⟩,he.incoming.trans hw⟩

theorem Interim.panel [DecidableEq I] (ht : Interim O H.banked R₀ R W U)
    (he : Reduced e U) (hy : Y.Prepared C R v) :
    Panel Y.forest.active W (e ∘ (Fintype.equivFin I).symm) :=
  Panel.of_space he ht.new hy.valid.zeroRight

theorem Interim.finish [DecidableEq I] (ht : Interim O H.banked R₀ R W U)
    {V : Matrix (I ⊕ Fin q.1) (Fin p) K}
    (he : Enlarged g b e U (R₀.submatrix (seats H S P) id) q V) :
    Terminals O (H.paid S P) R₀ W V ∧ Spans V (W-R) := by
  have hd := he.kept.trans ht.new
  refine ⟨ht.kept.extend he.kept hd ?_,hd⟩
  intro i hi
  exact he.incoming.atRow ⟨i,hi⟩

end Rank2.Forest.Terminals
