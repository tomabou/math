import Rank2.Forest.Letters

/-!
# Contracted memory
All data required to generate the next program is discrete. In
particular, pivot positions have already been read as finite labels.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit
open scoped Classical

variable {m p : ℕ} {K : Type} [Field K] {Y : Memory m p}
    {J : Journal Y} {C : Mid m K} {R : EntryTable m p K} {x : Probe p K}
    {P : Draft J} {r : P.Nodes}

def Memory.Canonical (Y : Memory m p) (b : Right m K) :=
  ∀ i, Y.forest.outPivot i = (Y.forest.tree i).outputPos b ∧
       Y.forest.inPivot i = (Y.forest.tree i).inputPos b

namespace Draft
open Charge

abbrev home (P : Draft J) : Y.nodes → P.Nodes := P.legal.home

def forest (z : P.Report) (a : Fin m → Fin 2) : Atlas m P.Nodes where
  active := P.D
  passive := fun i => !P.D i
  blocked := fun _ => false
  set := P.shape
  tree := P.tree
  selected := P.plan.select (ok z)
  outPivot := fun r => ((P.tree r).root,opposite (a (P.tree r).root))
  inPivot := fun r => ((P.tree r).root,a (P.tree r).root)

theorem carries (z : P.Report) (a : Fin m → Fin 2) :
    Carries Y.forest (forest z a) P.home := by
  have hh := P.legal.graph.partition
  exact ⟨Y.cover,⟨hh.inside,hh.cover,hh.apart⟩,P.legal.keeps⟩

theorem lock_if (z : P.Report) (a : Fin m → Fin 2)
    {j : Fin m} (hi : P.shape r j = true) (hf : freeze Y.forest Y.frozen J.frozen j = true) :
    P.plan.fromLocked r := by
  simp only [freeze,Bool.or_eq_true,decide_eq_true_eq] at hf
  have he : ∃ i, Y.forest.set i j = true ∧ P.plan.locked i = true := by
    rcases hf with hj|⟨i,hi,he⟩
    · obtain ⟨i,hj'⟩ := Y.cover.cover _ (Y.inside _ hj)
      exact ⟨i,hj',P.marked.old i j hj hj'⟩
    · exact ⟨i,he,(P.marked.internal i hi).2⟩
  obtain ⟨i,hj,hh⟩ := he
  have hr : P.home i = r := (carries z a).new.unique (P.legal.keeps i j hj) hi
  exact ⟨i,hh,hr ▸ P.legal.home_mem i⟩

def contract (z : P.Report) (a : Fin m → Fin 2) : Memory m p where
  nodes := P.Nodes
  finite := inferInstance
  forest := forest z a
  cover := (carries z a).new
  frozen := freeze Y.forest Y.frozen J.frozen
  stamp := deliver z
  free := free z
  inside := (carries z a).frozen_inside _ Y.inside
  held := fun _ _ hi hf => sealed z (lock_if z a hi hf)

variable {z : P.Report} {a : Fin m → Fin 2} {b : Right m K}

def Pins (P : Draft J) (a : Fin m → Fin 2) (b : Right m K) :=
  ∀ i, P.D i = true → a i = pivotIndex b i

theorem Pins.forest_eq (ha : P.Pins a b) (z : P.Report) :
    (contract z a).forest = P.plan.build b (ok z) := by
  have e (r : P.Nodes) := ha _ (P.legal.graph.partition.inside r _ (P.tree r).mem)
  have h₁ : (forest z a).outPivot = (fun r => (P.tree r).outputPos b) := by
    funext r
    exact Prod.ext rfl (congrArg opposite (e r))
  have h₂ : (forest z a).inPivot = (fun r => (P.tree r).inputPos b) := by
    funext r
    exact Prod.ext rfl (e r)
  change forest z a = _
  simp only [forest,Plan.build,assemble]
  rw [← P.tree_eq]
  exact congrArg₂ (fun u v => Atlas.mk P.D (fun i => !P.D i) (fun _ => false)
    P.shape P.tree (P.plan.select (ok z)) u v) h₁ h₂

theorem Pins.canonical (ha : P.Pins a b) (z : P.Report) :
    (contract z a).Canonical b := by
  unfold Memory.Canonical
  rw [ha.forest_eq z]
  exact fun _ => ⟨rfl,rfl⟩

theorem Screened.prepared (hz : P.Screened C R x z) (hp : P.Accurate C R x)
    (ha : P.Pins a (R*x)) : (contract z a).Prepared C R x := by
  have hs := hp.sound hz.exact
  refine ⟨⟨hp.live,hp.oriented,fun i => (hz.delivered hp i).1⟩,?_,
    fun i => (hz.delivered hp i).2,fun i => hs.selected i,fun _ => rfl⟩
  rw [ha.forest_eq z]
  exact hs.valid

theorem transition (z : P.Report) (a : Fin m → Fin 2) :
    Transition (Y.cover.counts Y.frozen) ((contract z a).cover.counts (contract z a).frozen)
      (Fintype.card (Added Y.forest.active P.D))
      (Fintype.card Y.nodes + Fintype.card (Added Y.forest.active P.D) - Fintype.card P.Nodes)
      (number J.assigned) (mass Y.forest J.frozen) := by
  exact (carries z a).progress J.assigned P.marked.assigned (P.marked.keep P.legal (ok z))
    (freeze_mass Y.cover J.frozen Y.clear
      (fun i hi => P.marked.assigned i (P.marked.internal i hi).1))

end Draft
end Rank2.Forest
