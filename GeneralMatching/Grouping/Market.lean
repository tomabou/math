import GeneralMatching.Grouping.Fold

/-! 一時縮約から印の輸送の接続関係を作る。平行辺は別の番号を持つ。 -/
namespace GM
open Finset Peel Marks
noncomputable section

variable {g : Ends} {F : Tree} {G : Network} {K L : Cycles}
  {V E T U S H A B N : Nodes} {n i j e u v : ℕ} {q : List Ports}
  {z : Peel.Record}

def across (g : Ends) (A T : Nodes) : Nodes :=
  T.filter fun e => (g.a e ∈ A ∧ g.b e ∉ A) ∨ (g.b e ∈ A ∧ g.a e ∉ A)
def srcA (g : Ends) (A : Nodes) (e : ℕ) := if g.a e ∈ A then g.a e else g.b e
def dstB (g : Ends) (A : Nodes) (e : ℕ) := if g.a e ∈ A then g.b e else g.a e

theorem across_link (he : e ∈ across g A T) :
    e ∈ T ∧ g.joins (srcA g A e) e (dstB g A e) ∧ srcA g A e ∈ A ∧ dstB g A e ∉ A := by
  obtain ⟨hm,h|h⟩ := mem_filter.mp he
  · simp [hm,srcA,dstB,h.1,h.2,Ends.joins]
  · simp [hm,srcA,dstB,h.1,h.2,Ends.joins]

theorem to_across (he : e ∈ T) (a : g.joins i e j) (hi : i ∈ A) (hj : j ∉ A) :
    e ∈ across g A T ∧ srcA g A e = i ∧ dstB g A e = j := by
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [across,he,srcA,dstB,hi,hj]

namespace Layout
variable (h : Layout F g T N K n z A B H)
include h

theorem arc (hi : i ∈ A) (hj : j ∉ A) (a : g.adj T i j) :
    Marks.adj (across g A T) (srcA g A) (h.fold.group ∘ dstB g A) i (h.fold.group j) := by
  obtain ⟨e,he,ha⟩ := a
  obtain ⟨hm,e1,e2⟩ := to_across he ha hi hj
  exact ⟨e,hm,e1,congrArg h.fold.group e2⟩

def market (h : Layout F g T N K n z A B H) : Market where
  A := A
  D := h.fold.B \ A
  V := F.R \ A
  E := across g A T
  a := srcA g A
  b := h.fold.group ∘ dstB g A
  c := h.fold.group
  links := by
    intro e he
    obtain ⟨hm,a,p,q⟩ := across_link he
    exact ⟨p,h.right (mem_sdiff.mpr ⟨(a.both (h.within _ hm)).2,q⟩)⟩
  belongs := fun _ hi => h.right hi
  feasible := by
    obtain ⟨f,ok⟩ := h.split.chosen.assigns
    have sep (i) (hi : i ∈ A) : f i ∉ A :=
      disjoint_left.mp h.split.chosen.apart.symm (ok.maps _ hi)
    refine ⟨f,fun i hi => mem_sdiff.mpr ⟨h.mate (ok.maps _ hi),sep i hi⟩,?_,ok.inj⟩
    intro i hi
    have ea := h.arc hi (sep i hi) (ok.edge i hi)
    rw [(h.fixed (mem_union_right _ (ok.maps _ hi))).2] at ea
    exact ea

theorem member_eq (hi : i ∈ h.market.D) : h.market.members i = h.fold.block i := by
  ext j
  rw [Market.mem_members]
  refine ⟨?_,fun hj => ⟨h.right_old hi hj,h.fold.group_eq (mem_sdiff.mp hi).1 hj⟩⟩
  rintro ⟨hj,e⟩
  exact (show h.fold.group j = i from e) ▸ (h.fold.member (mem_sdiff.mp hj).1).2

theorem guard (hi : i ∈ F.R \ A) (adj : g.adj T i j) (hj : j ∉ A) :
    h.fold.group j = h.fold.group i := by
  obtain ⟨e,he,a⟩ := adj
  by_cases hm : e ∈ H
  · exact (h.same hm a).symm
  exact False.elim (((h.split.guard.joined (mem_sdiff.mpr ⟨he,hm⟩) a).resolve_left
    (mem_sdiff.mp hi).2) |> hj)

theorem region : Region g F.R T h.market := by
  refine ⟨h.left_root,sdiff_subset,disjoint_sdiff,?_,?_⟩
  · intro i hi
    rw [h.member_eq hi]
    by_cases a : i ∈ F.I
    · rw [h.fold.single i (mem_sdiff.mp hi).1 a,card_singleton]; exact Nat.odd_iff.mpr rfl
    exact h.fold.odd _ (mem_sdiff.mp hi).1 a
  · intro i hi j a
    by_cases ha : j ∈ A
    · exact Or.inr ⟨ha,h.arc ha (mem_sdiff.mp hi).2 a.symm⟩
    have root : j ∈ F.R := by
      obtain ⟨e,he,t⟩ := a
      exact (t.both (h.within _ he)).2
    exact Or.inl ⟨mem_sdiff.mpr ⟨root,ha⟩,h.guard hi a ha⟩

theorem market_fresh : N ⊆ h.market.D :=
  fun _ hi => mem_sdiff.mpr ⟨h.item hi,fun ha => disjoint_left.mp h.sep hi (h.left_root ha)⟩

theorem access (_hi : i ∈ h.market.A) (a : h.market.R i j) :
    (g.rename h.fold.group).adj T i j := by
  obtain ⟨e,he,rfl,rfl⟩ := a
  obtain ⟨hm,edge,hsrc,_⟩ := across_link he
  exact ⟨_,hm,by
    have ad := edge.rename h.fold.group
    rw [h.left_group hsrc] at ad; exact ad⟩

theorem touch (hi : i ∈ h.market.D) (a : (g.rename h.fold.group).adj T i j) (ne : i ≠ j) :
    j ∈ A := by
  obtain ⟨e,he,t⟩ := a
  have away (u v) (a : g.joins u e v) (ei : h.fold.group u = i) (ej : h.fold.group v = j) :
      j ∈ A := by
    have ni : u ∉ A := fun t =>
      (mem_sdiff.mp hi).2 (((h.left_group t).symm.trans ei) ▸ t)
    by_cases hv : v ∈ A
    · exact ((h.left_group hv).symm.trans ej) ▸ hv
    have eq := h.guard (mem_sdiff.mpr ⟨(a.both (h.within _ he)).1,ni⟩) ⟨e,he,a⟩ hv
    exact (ne (ei.symm.trans (eq.symm.trans ej))).elim
  rcases t with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact away _ _ (.inl ⟨rfl,rfl⟩) ha hb
  · exact away _ _ (.inr ⟨rfl,rfl⟩) hb ha

end Layout
end
end GM
