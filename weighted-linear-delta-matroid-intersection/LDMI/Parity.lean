import LDMI.Laminar
import Mathlib.Tactic.Linarith

/-! The nonnegative pair-cost problem and the ordinary state invariant.
The observable part of (3) is an equivalence for every principal test set.
It composes under symmetric difference and suffices for all uses of (3). -/

open Finset
open scoped symmDiff
namespace LDMI

structure Problem (V K W : Type*) where
  f : Frame V
  M : Mat V K
  c : V → W

structure State (V K W : Type*) where
  F : Finset V
  S : Finset V
  d : Dual V W
  A : Mat V K

variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W]
  {I : Problem V K W} {r : State V K W} {G : Finset V}

namespace Problem

variable (I)

structure Good : Prop where
  frame : I.f.Ok
  alt : Alt I.M
  nonneg : ∀ x ∈ I.f.real, 0 ≤ I.c x

def cost (G : Finset V) := ∑ x ∈ G, I.c x

def Choice (G : Finset V) := G ⊆ I.f.real ∧ Paired I.f.mate G
def Feasible (G : Finset V) := I.Choice G ∧ Reg I.M (I.f.req ∪ G)
def Spec : Option (Finset V) → Prop
  | some G => I.Feasible G ∧ ∀ H, I.Feasible H → I.cost G ≤ I.cost H
  | none => ¬∃ G, I.Feasible G

def init : State V K W where
  F := ∅
  S := I.f.req
  d := ⟨∅, fun _ => ∅, fun _ => 0, fun i => if i ∈ I.f.real then I.c i else 0⟩
  A := I.M
end Problem

namespace State
variable (r)
def live (f : Frame V) := f.live r.d.cuts r.S
def used (f : Frame V) := (f.req \ r.S) ∪ r.F
def lower (I : Problem V K W) := I.cost r.F - r.d.value r.S
end State

def Represents (I : Problem V K W) (r : State V K W) :=
  ∀ Z ⊆ r.S ∪ I.f.real, Reg r.A (I.f.aux r.d.cuts ∪ Z) ↔ Reg I.M (r.used I.f ∆ Z)

structure Balanced (I : Problem V K W) (r : State V K W) : Prop where
  pair : ∀ i ∈ I.f.real, r.d.a i + r.d.a (I.f.mate i) =
    change r.F I.c i + change r.F I.c (I.f.mate i)
  bud : ∀ b ∈ r.d.cuts, r.d.a b + r.d.a (I.f.mate b) = r.d.q b

structure Ordinary (I : Problem V K W) (r : State V K W) : Prop where
  good : I.Good
  req : r.S ⊆ I.f.req
  choice : I.Choice r.F
  alt : Alt r.A
  lam : Lam I.f r.d
  repr : Represents I r
  norm : Normal I.f r.d r.A (r.live I.f)
  bal : Balanced I r
  valid : r.d.Valid r.A (r.live I.f)

omit [Fintype V] [Field K] [LinearOrder W] [IsStrictOrderedRing W] in
theorem Balanced.aux (b : Balanced I r) (l : Lam I.f r.d) :
    r.d.value (I.f.aux r.d.cuts) = ∑ h ∈ r.d.cuts, r.d.q h := by
  rw [Dual.value, l.ok.sum_aux l.bank]
  exact sum_congr rfl b.bud

omit [Fintype V] [Field K] [LinearOrder W] [IsStrictOrderedRing W] in
theorem Balanced.selected (b : Balanced I r) (g : I.Choice G) :
    r.d.value G = I.cost (r.F ∆ G) - I.cost r.F := by
  rw [Dual.value, g.2.sum_eq (b := change r.F I.c) (fun i hi => b.pair i (g.1 hi))]
  exact sum_change ..

theorem Problem.Good.start (g : I.Good) : Ordinary I I.init := by
  have a := g.frame
  refine ⟨g,Subset.refl _,⟨empty_subset _,Paired.empty _⟩,g.alt,?_,?_,?_,?_,?_⟩
  · exact ⟨a, empty_subset _, by simp [init], by simp [init], by simp [init],
      by simp [init], by simp [init]⟩
  · intro Z _
    simp [init, State.used, show (∅ : Finset V) ∆ Z = Z by ext; grind]
  · constructor <;> simp [init]
  · constructor
    · intro i hi
      simp [init,hi,a.paired.mem hi,change]
    · simp [init]
  · constructor
    · simp [init]
    · intro x _ y _ _
      have nn : ∀ i, 0 ≤ I.init.d.a i := fun i => by
        simp only [init]; split
        · exact g.nonneg _ ‹_›
        · exact le_rfl
      rw [show I.init.d.distance x y = 0 by simp [init,Dual.distance]]
      exact add_nonneg (nn _) (nn _)

namespace Ordinary

-- Retain the invariant as the receiver of the access lemmas.
set_option linter.unusedSectionVars false

variable (o : Ordinary I r)
include o

theorem aux_live : I.f.aux r.d.cuts ⊆ r.live I.f := by
  unfold State.live Frame.live Frame.core; grind

theorem real_live : I.f.real ⊆ r.live I.f := by
  unfold State.live Frame.live Frame.core; grind

theorem roots_live : r.S ⊆ r.live I.f := by
  unfold State.live Frame.live; grind

theorem core_live : I.f.core r.d.cuts ⊆ r.live I.f := subset_union_left

theorem disjoint : Disjoint (I.f.core r.d.cuts) r.S :=
  (o.lam.ok.core_req o.lam.bank).mono_right o.req

theorem avail : Disjoint (I.f.aux r.d.cuts) (r.S ∪ I.f.real) := by
  have h := o.lam.ok.aux_disjoint o.lam.bank
  exact h.mono_right (union_subset (o.req.trans subset_union_right) subset_union_left)

theorem base : Reg I.M (r.used I.f) := by
  have h := o.norm.reg_aux o.lam o.alt o.aux_live (Subset.refl _)
  have e := o.repr ∅ (empty_subset _)
  rw [union_empty, show r.used I.f ∆ ∅ = r.used I.f by ext; grind] at e
  exact e.mp h

theorem toggle (g : I.Choice G) : I.Choice (r.F ∆ G) :=
  ⟨by have := g.1; have := o.choice.1; grind, o.choice.2.symmDiff g.2⟩

theorem test (g : I.Feasible G) :
    Reg r.A (I.f.aux r.d.cuts ∪ (r.S ∪ (r.F ∆ G))) := by
  have h := (o.toggle g.1).1
  rw [o.repr _ (by grind)]
  have hr := o.req
  have hs := o.lam.ok.sep
  have h1 := o.choice.1
  have h2 := g.1.1
  rw [show r.used I.f ∆ (r.S ∪ (r.F ∆ G)) = I.f.req ∪ G by
    unfold State.used; ext; grind]
  exact g.2

theorem cost_delta (g : I.Choice G) :
    r.d.value (r.F ∆ G) = I.cost G - I.cost r.F := by
  rw [o.bal.selected (o.toggle g), xor_cancel]

theorem odd_hits (g : I.Choice G) {b : V} (hb : b ∈ r.d.cuts) :
    ((I.f.aux r.d.cuts ∪ (r.S ∪ G)) ∩ r.d.inside b).card % 2 = 1 := by
  have hd := o.avail
  have h0 := (r.d.under b).trans (o.lam.sub b hb)
  have h1 := o.disjoint
  have h2 := (o.lam.real_part hb g.2 g.1).even
  have h3 := o.lam.aux_odd hb
  have hg := g.1
  rw [show (I.f.aux r.d.cuts ∪ (r.S ∪ G)) ∩ r.d.inside b =
        I.f.aux r.d.cuts ∩ r.d.inside b ∪ G ∩ r.d.inside b by ext; grind,
      card_union_of_disjoint (by grind)]
  omega

theorem bound (g : I.Feasible G) : r.lower I ≤ I.cost G := by
  have t := o.toggle g.1
  have ht := t.1
  have sub : I.f.aux r.d.cuts ∪ (r.S ∪ (r.F ∆ G)) ⊆ r.live I.f :=
    union_subset o.aux_live (union_subset o.roots_live (ht.trans o.real_live))
  have hl := o.valid.reg_bound o.alt sub (o.test g)
  have eq : r.d.tax (I.f.aux r.d.cuts ∪ (r.S ∪ (r.F ∆ G))) =
      r.d.value (I.f.aux r.d.cuts) := by
    rw [o.bal.aux o.lam]
    exact sum_congr rfl fun i hi => if_pos (o.odd_hits t hi)
  have h1 := o.avail
  have h2 := o.lam.ok.sep
  have h3 := o.req
  have e : r.d.value (I.f.aux r.d.cuts ∪ (r.S ∪ (r.F ∆ G))) =
      r.d.value (I.f.aux r.d.cuts) + (r.d.value r.S + r.d.value (r.F ∆ G)) := by
    unfold Dual.value
    rw [sum_union (by grind), sum_union (s₁ := r.S) (by grind)]
  rw [eq,e,o.cost_delta g.1] at hl
  unfold State.lower
  linarith only [hl]

theorem finish (e : r.S = ∅) : I.Spec (some r.F) := by
  refine ⟨⟨o.choice,?_⟩,fun G h => ?_⟩
  · simpa [State.used,e] using o.base
  · simpa [State.lower,e,Dual.value] using o.bound h

theorem unbounded (grow : ∀ c : W, ∃ r' : State V K W, Ordinary I r' ∧ c < r'.lower I) :
    I.Spec none := by
  rintro ⟨G,h⟩
  obtain ⟨r',o',e⟩ := grow (I.cost G)
  exact e.not_ge (o'.bound h)

end Ordinary
end LDMI
