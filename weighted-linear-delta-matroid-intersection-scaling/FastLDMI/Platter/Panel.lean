import FastLDMI.Global.Badge.Read
import FastLDMI.Global.Finder.Count
import FastLDMI.Global.Spoke.Cell

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U]
    {P : Input V K} {L A B : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {e : U → V} {k : U}
    {Y : Badge.Info V K} {Z : V → Badge.Info V K} {H D : Finset V}
    {z : V → Spoke.Cell V K} {u : Record U K} {v : Axis V} {a : Axis U}
    {N M R γ b c t n f : ℕ} {ε : ℝ}

theorem all_eq : Isle.inside (univ : Finset V) = All := by
  funext i
  exact propext (iff_of_true (mem_univ _) trivial)

theorem members (m : V → V) (h : V) :
    Isle.inside (part univ m h) = region All m h := by rw [part_def,all_eq]

/-- The mathematical record of a root may use tied levels. Its physical
representative need not be recomputed in the forest. -/
structure Site (P : Input V K) (x : Bed V K) (L : Matrix V V K) (h : V)
    (Y : Badge.Info V K) : Prop where
  contained : Badge.Contained (region All x.m h) Y
  correct : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span (region All x.m h) e → ∀ k, e k = h →
    ∃ w : Board k (Y.read e), w.exact (P.tile e x.q L) (· ⊆ univ)

def Showing (P : Input V K) (x : Bed V K) (L : Matrix V V K)
    (Y : Badge.Info V K) := ∀ h, x.m h = h → Site P x L h Y

def Tall (m : V → V) (Y : Badge.Info V K) (H : Finset V) :=
  ∀ i j, m i ∈ H → m i = m j → Y.height i = Y.height j → i = j

def Short (m : V → V) (Y : Badge.Info V K) (H : Finset V) :=
  ∀ i, m i ∉ H → Y.height i ≤ (Y.output i).card

theorem initial (r : Badge.Ready P All x L Y) : Showing P x L Y := by
  intro h t
  have q := r h trivial
  rw [t] at q
  exact ⟨q.supported,q.correct⟩

theorem tall (r : Badge.Ready P All x L Y) (H : Finset V) : Tall x.m Y H :=
  fun i j _ t => (r i trivial).distinct _ _ ⟨trivial,rfl⟩ ⟨trivial,t.symm⟩

namespace Showing
variable (d : Showing P x L Y) (s : Surface P All x L)
include d s

theorem separated (n : x.m i ≠ x.m j) :
    j ∉ Y.output i ∧ Y.physical i j = 0 ∧ Y.transform i j = 0 ∧ Y.grade i j = 0 :=
  (d _ (s.fixed i trivial)).contained i ⟨trivial,rfl⟩ j (fun a => n a.2.symm)

theorem valid (j : Names x.m) :
    ∃ w : Board (s.ports j) (Y.read Subtype.val),
      w.exact (Outputs P x L id j) (· ⊆ univ) :=
  (d j.val (s.name_center (Span.all V) j).2).correct (s.child (Span.all V) j) _ rfl

def shelf : Shelf s.ports K where
  item _ := Y.read Subtype.val
  valid j := (d.valid s j).choose

theorem exact (j : Names x.m) :
    ((d.shelf s).valid j).exact (Outputs P x L id j) (cutMask (name x.m) univ j) := by
  have w : cutMask (name x.m) univ j = (· ⊆ univ) := by
    funext J
    exact propext (iff_of_true (fun _ _ => (mem_cut _).mpr (mem_univ _)) (subset_univ _))
  rw [w]
  exact (d.valid s j).choose_spec

theorem full : (d.shelf s).slots.usable = univ := by
  apply eq_univ_of_forall
  intro i
  exact ((d.shelf s).usable ⟨i,rfl⟩).mpr (mem_univ _)

theorem slots : (d.shelf s).slots = ⟨x.m,univ,Y.height⟩ := by
  have a : (d.shelf s).slots.height = Y.height :=
    funext fun i => (d.shelf s).height ⟨i,rfl⟩
  exact congrArg₂ (Slots.mk x.m) (d.full s) a

theorem rows : (d.shelf s).rows = Y.grade := by
  ext i j
  let v : Part (name x.m) (name x.m i) := ⟨i,rfl⟩
  rw [show (d.shelf s).rows i = _ from (d.shelf s).row v]
  by_cases t : name x.m j = name x.m i
  · exact congrFun (atV_lone _ (name x.m i) _) ⟨j,t⟩
  have b := (d.separated s (fun m => t (name_eq.mpr m.symm))).2.2.2
  rw [b]
  exact congrFun (atV_lone_ne _ t _) ⟨j,rfl⟩

end Showing

end
end FastLDMI.Platter
