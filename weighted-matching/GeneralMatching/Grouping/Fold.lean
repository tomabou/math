import GeneralMatching.Grouping.Labels

/-! 閉路ごとに根をまとめ、残りの根は一つずつ保つ。 -/
namespace GM
open Finset Peel Marks
noncomputable section

variable {g : Ends} {F : Tree} {G : Network} {K L : Cycles}
  {V E T U S H A B N : Nodes} {n i j e u v : ℕ} {q : List Ports}
  {z : Peel.Record}

def groups (g : Ends) (V H N : Nodes) := (V \ seen g H) ∪ N
def chunk (N : Nodes) (K : Cycles) (i : ℕ) := if i ∈ N then ringV K i else {i}

structure Layout (F : Tree) (g : Ends) (T N : Nodes) (K : Cycles)
    (n : ℕ) (z : Peel.Record) (A B H : Nodes) : Prop where
  split : Split g n T z A B H
  within : Within g F.R T
  new : Disjoint N F.I
  label : Label g H N K

namespace Layout
variable (h : Layout F g T N K n z A B H)
include h

theorem on_root : seen g H ⊆ F.R :=
  (sub_seen h.split.sub).trans (seen_sub h.within)

theorem free : A∪B ⊆ F.R \ seen g H := by
  intro i hi
  exact mem_sdiff.mpr ⟨seen_sub h.within (h.split.chosen.subset hi),
    disjoint_left.mp h.split.separate.symm hi⟩

theorem sep : Disjoint N F.R := Disjoint.mono_right F.roots h.new

theorem together : Parts F.R (groups g F.R H N) (chunk N K) := by
  have p : Parts (F.R\seen g H) (F.R\seen g H) (chunk N K) := by
    apply (Parts.singleton _).congr
    intro i hi
    exact if_neg (disjoint_left.mp h.sep.symm (mem_sdiff.mp hi).1)
  have q : Parts (seen g H) N (chunk N K) :=
    h.label.vertices.congr (fun _ hi => if_pos hi)
  have r := p.union q disjoint_sdiff.symm
  rw [sdiff_union_of_subset h.on_root] at r
  exact r

def fold (h : Layout F g T N K n z A B H) : Tree.Fold F where
  B := groups g F.R H N
  block := chunk N K
  parts := h.together
  single := fun _ _ hi => if_neg (disjoint_left.mp h.new.symm hi)
  odd := by
    intro i hi hn
    have t := (mem_union.mp hi).resolve_left (fun ha => hn (F.roots (mem_sdiff.mp ha).1))
    rw [chunk,if_pos t,(h.label.cycle _ t).card]
    exact Nat.odd_iff.mpr (h.label.cycle _ t).odd
  large := by
    intro i hi hn
    have t := (mem_union.mp hi).resolve_left (fun ha => hn (F.roots (mem_sdiff.mp ha).1))
    rw [chunk,if_pos t,(h.label.cycle _ t).card]
    exact (h.label.cycle _ t).size

theorem fresh : h.fold.fresh = N := by
  ext i
  simp only [Tree.Fold.fresh,fold,groups,mem_sdiff,mem_union]
  have : i ∈ F.R → i ∈ F.I := fun t => F.roots t
  have : i ∈ N → i ∉ F.I := fun t => disjoint_left.mp h.new t
  tauto

theorem item (hi : i ∈ N) : i ∈ h.fold.B := mem_union_right _ hi

theorem block_new (hi : i ∈ N) : h.fold.block i = ringV K i := if_pos hi

theorem block_old (hi : i ∈ F.R) : h.fold.block i = {i} := if_neg (disjoint_left.mp h.sep.symm hi)

theorem loose (hi : i ∈ F.R \ seen g H) : i ∈ h.fold.B ∧ h.fold.group i = i := by
  have hb : i ∈ h.fold.B := mem_union_left _ hi
  exact ⟨hb,h.fold.group_eq hb (by rw [h.block_old (mem_sdiff.mp hi).1]; exact mem_singleton_self _)⟩

theorem contracted (hi : i ∈ N) (hv : v ∈ ringV K i) : h.fold.group v = i :=
  h.fold.group_eq (h.item hi) (by rw [h.block_new hi]; exact hv)

theorem same (he : e ∈ H) (a : g.joins i e j) : h.fold.group i = h.fold.group j := by
  obtain ⟨k,hk,hm⟩ := h.label.edges.mem.mp he
  obtain ⟨hi,hj⟩ := a.both ((h.label.cycle k hk).within _ hm)
  exact (h.contracted hk hi).trans (h.contracted hk hj).symm

theorem fixed (hi : i ∈ A∪B) : i ∈ h.fold.B ∧ h.fold.group i = i := h.loose (h.free hi)

theorem left : A ⊆ h.fold.B := fun _ hi => (h.fixed (mem_union_left _ hi)).1
theorem mate : B ⊆ h.fold.B := fun _ hi => (h.fixed (mem_union_right _ hi)).1

theorem left_root : A ⊆ F.R := subset_union_left.trans (h.free.trans sdiff_subset)

theorem left_group (hi : i ∈ A) : h.fold.group i = i := (h.fixed (mem_union_left _ hi)).2

theorem preimage (hi : i ∈ F.R) (ha : h.fold.group i ∈ A) : h.fold.group i = i := by
  have hv := (h.fold.member hi).2
  rw [h.block_old (h.left_root ha),mem_singleton] at hv
  exact hv.symm

theorem right (hi : i ∈ F.R \ A) : h.fold.group i ∈ h.fold.B \ A := by
  obtain ⟨hr,ha⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨(h.fold.member hr).1,fun t => ha (h.preimage hr t ▸ t)⟩

theorem right_old (hi : i ∈ h.fold.B \ A) (hv : v ∈ h.fold.block i) : v ∈ F.R \ A := by
  obtain ⟨hb,ha⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨h.fold.parts.sub hb hv,fun av =>
    ha (((h.left_group av).symm.trans (h.fold.group_eq hb hv)) ▸ av)⟩

theorem fresh_eq (hi : i ∈ h.fold.B) : block h.fold.grow N i = h.fold.block i := by
  rw [block]
  split
  · next hn => exact if_neg (disjoint_left.mp h.new hn)
  · next no =>
    have hr := (mem_sdiff.mp ((mem_union.mp hi).resolve_right no)).1
    exact (h.block_old hr).symm

end Layout
end
end GM
