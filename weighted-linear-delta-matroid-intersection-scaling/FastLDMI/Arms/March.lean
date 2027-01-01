import FastLDMI.Arms.Twin

/-! # Ordered regions with a one-row contact to all later vertices

A march processes the indicated list of saturated components. The first
set includes the unprocessed tail, the second one is just that tail.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f g : V → K}
    {X Y : Site V K} {L P R : List (Site V K)}

inductive March (h : V → V) (B : Matrix V V K) :
    Finset V → List (Site V K) → Finset V → Prop
  | nil (t : Finset V) : March h B t [] t
  | cons {s X t L u} : X.Active h B → s = X.zone ∪ t →
      Cross B X.zone t X.normal (B X.pivot) → March h B t L u → March h B s (X :: L) u

namespace March

theorem step (a : March h B s (X :: L) u) :
    ∃ t, X.Active h B ∧ s = X.zone ∪ t ∧ Cross B X.zone t X.normal (B X.pivot) ∧
      March h B t L u := by
  cases a with
  | cons x k m n => exact ⟨_,x,k,m,n⟩

theorem last (a : March h B s [] u) : s = u := by cases a;rfl

theorem sub (a : March h B s L t) : t ⊆ s := by
  induction a with
  | nil => exact Subset.rfl
  | cons _ e _ _ ih => rw [e];exact ih.trans subset_union_right

theorem whole (a : March h B s L t) (k : Whole h s) : Whole h t := by
  induction a with
  | nil => exact k
  | @cons s X t _ _ x e m _ ih =>
    apply ih
    rw [show t = s \ X.zone from by
      rw [e,union_sdiff_cancel_left m.disjoint]]
    exact k.diff x.whole

theorem join (a : March h B s P t) (b : March h B t R u) :
    March h B s (P ++ R) u := by
  induction a with
  | nil => exact b
  | cons x e m _ ih => exact .cons x e m (ih b)

theorem split (a : March h B s (P ++ R) t) :
    ∃ u, March h B s P u ∧ March h B u R t := by
  induction P generalizing s with
  | nil => exact ⟨s,.nil _,a⟩
  | cons X P ih =>
    obtain ⟨_,x,e,m,n⟩ := a.step
    obtain ⟨v,l,r⟩ := ih n
    exact ⟨_,.cons x e m l,r⟩

theorem member (a : March h B s L t) (m : X ∈ L) :
    X.Active h B ∧ X.zone ⊆ s ∧ Disjoint X.zone t := by
  induction a with
  | nil => simp at m
  | cons x e c r ih =>
    rw [e]
    rcases List.mem_cons.mp m with rfl|n
    · exact ⟨x,subset_union_left,c.disjoint.mono_right r.sub⟩
    obtain ⟨k,l,z⟩ := ih n
    exact ⟨k,l.trans subset_union_right,z⟩

theorem lift (a : March h B s L t) (d : Disjoint s u)
    (p : ∀ X ∈ L, ∀ i ∈ X.zone, ∀ j ∈ u, B i j = X.normal i * B X.pivot j) :
    March h B (s ∪ u) L (t ∪ u) := by
  induction a with
  | nil => exact .nil _
  | @cons s X t L _ x e c r ih =>
    rw [e,disjoint_union_left] at d
    refine .cons x (by rw [e,union_assoc]) ⟨?_,?_⟩ (ih d.2 (fun _ m => p _ (.tail _ m)))
    · exact disjoint_union_right.mpr ⟨c.disjoint,d.1⟩
    intro i m j n
    rcases mem_union.mp n with z|z
    · exact c.entries _ m _ z
    exact p _ (.head _) _ m _ z

theorem zero (a : March h B s L t) (c : Cross B s u 0 0) :
    March h B (s ∪ u) L (t ∪ u) := by
  apply a.lift c.disjoint
  intro X m i n j p
  obtain ⟨k,z,_⟩ := a.member m
  simp [c.entries _ (z n) _ p,c.entries _ (z k.mem) _ p]

theorem finish (a : March h B s L ∅) (c : Cross B s u 0 0) :
    March h B (s ∪ u) L u := by simpa using a.zero c

end March
end FastLDMI.Arms
