import GeneralMatching.Forest.Network
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! 無向辺に載った自然数の量を両向きに数える。複製した辺の列は構築しない。 -/
namespace GM
open Finset
noncomputable section

abbrev Dart := ℕ × Bool
def darts (E : Nodes) := E ×ˢ (univ : Finset Bool)
def Ends.tail (g : Ends) (d : Dart) := if d.2 then g.b d.1 else g.a d.1
def Ends.head (g : Ends) (d : Dart) := if d.2 then g.a d.1 else g.b d.1
def mass (x : ℕ → ℕ) (d : Dart) := x d.1

def load (g : Ends) (E : Nodes) (x : ℕ → ℕ) (S : Nodes) :=
  ∑ d ∈ darts E with g.tail d ∈ S, mass x d

def traffic (g : Ends) (E : Nodes) (x : ℕ → ℕ) (S T : Nodes) :=
  ∑ d ∈ darts E with g.tail d ∈ S ∧ g.head d ∈ T, mass x d

variable {g : Ends} {V E S T U W I : Nodes} {x : ℕ → ℕ} {i j e : ℕ} {d : Dart}
  {A : Type} [AddCommMonoid A]

@[simp] theorem mem_darts : d ∈ darts E ↔ d.1 ∈ E := by simp [darts]

theorem Ends.joins_dart (g : Ends) (d : Dart) : g.joins (g.tail d) d.1 (g.head d) := by
  rcases d with ⟨e,_|_⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem Ends.joins.dart (h : g.joins i e j) :
    ∃ d : Dart, d.1 = e ∧ g.tail d = i ∧ g.head d = j := by
  rcases h with h|h
  · exact ⟨(e,false),rfl,h⟩
  · exact ⟨(e,true),rfl,h⟩

theorem sum_darts (E : Nodes) (a : Dart → A) :
    ∑ d ∈ darts E, a d = ∑ e ∈ E, (a (e,false)+a (e,true)) := by
  rw [darts,sum_product]
  exact sum_congr rfl fun e _ => by rw [show (univ : Finset Bool) = {false,true} by decide,sum_insert (by decide),sum_singleton]

theorem load_eq (g : Ends) (E : Nodes) (x : ℕ → ℕ) (S : Nodes) :
    load g E x S = ∑ e ∈ E, ((if g.a e ∈ S then x e else 0) +
      (if g.b e ∈ S then x e else 0)) := by
  rw [load,sum_filter,sum_darts]; rfl

theorem load_mono (h : S ⊆ T) : load g E x S ≤ load g E x T :=
  sum_le_sum_of_subset (monotone_filter_right _ fun _ hv => h hv)

namespace traffic

theorem symm (g : Ends) (E : Nodes) (x : ℕ → ℕ) (S T : Nodes) :
    traffic g E x S T = traffic g E x T S := by
  unfold traffic
  rw [sum_filter,sum_filter,sum_darts,sum_darts]
  refine sum_congr rfl fun e _ => ?_
  simp only [Ends.tail,Ends.head,Bool.false_eq_true,if_false,if_true,mass]
  rw [add_comm]; simp only [and_comm]

theorem le : traffic g E x S T ≤ load g E x S :=
  sum_le_sum_of_subset (monotone_filter_right _ fun _ => And.left)

theorem mono (h : S ⊆ T) (k : U ⊆ W) : traffic g E x S U ≤ traffic g E x T W :=
  sum_le_sum_of_subset (monotone_filter_right _ fun _ p => ⟨h p.1,k p.2⟩)

theorem restrict (h : ∀ d ∈ darts E, g.tail d ∈ S → g.head d ∈ T → 0 < mass x d →
    g.tail d ∈ U ∧ g.head d ∈ W) : traffic g E x S T ≤ traffic g E x U W := by
  unfold traffic
  rw [sum_filter,sum_filter]
  refine sum_le_sum (fun d hd => ?_)
  split
  · next he =>
    by_cases hz : mass x d = 0
    · simp [hz]
    rw [if_pos (h d hd he.1 he.2 (Nat.pos_of_ne_zero hz))]
  · exact Nat.zero_le _

theorem all (h : ∀ d ∈ darts E, g.tail d ∈ S → 0 < mass x d → g.head d ∈ T) :
    traffic g E x S T = load g E x S := by
  apply le_antisymm le
  rw [traffic,load,sum_filter,sum_filter]
  refine sum_le_sum (fun d hd => ?_)
  split
  · next he =>
    by_cases hz : mass x d = 0
    · simp [hz]
    rw [if_pos ⟨he,h _ hd he (Nat.pos_of_ne_zero hz)⟩]
  · exact Nat.zero_le _

theorem union (g : Ends) (E : Nodes) (x : ℕ → ℕ) (U : Nodes) (h : Disjoint S T) :
    traffic g E x (S∪T) U = traffic g E x S U + traffic g E x T U := by
  simp only [traffic,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  have : g.tail d ∈ S → g.tail d ∉ T := fun p => disjoint_left.mp h p
  by_cases hv : g.tail d ∈ S
  · simp [hv,this hv]
  · simp [hv]

theorem parts {f : ℕ → Nodes} (h : Parts S I f) (g : Ends) (E : Nodes) (x : ℕ → ℕ) (T : Nodes) :
    traffic g E x S T = ∑ i ∈ I, traffic g E x (f i) T := by
  rw [←h.cover]
  have pair := h.sep
  clear h
  induction I using Finset.induction_on with
  | empty => simp [traffic]
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi,union _ _ _ _ (disjoint_left.mpr (by
      intro v hv hu; obtain ⟨j,hj,hm⟩ := mem_biUnion.mp hu
      exact disjoint_left.mp (pair (mem_insert_self ..) (mem_insert_of_mem hj) (fun eq => hi (eq.symm ▸ hj))) hv hm))]
    rw [ih (fun a ha b hb => pair (mem_insert_of_mem ha) (mem_insert_of_mem hb))]

end traffic
end
end GM
