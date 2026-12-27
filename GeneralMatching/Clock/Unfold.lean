import GeneralMatching.Clock.Crown

/-! 内側の一つの根だけを除き、その子を露出する。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g v x z d n : ℕ} {S T : Nodes}
variable {F H : Tree} {G : Network} {K L : Cycles} {y y' : ℕ → ℝ} {δ τ : ℝ} {M : List ℕ}


structure Unfold (F : Tree) (y : ℕ → ℝ) (z : ℕ) : Prop where
  root : z ∈ F.R
  branch : z ∈ F.branch
  zero : y z = 0

namespace Unfold
variable (u : Unfold F y z)
include u

theorem keep : F.Keep (F.I.erase z) := by
  refine ⟨erase_subset ..,fun i hi => mem_erase.mpr ⟨fun h => (Tree.mem_branch.mp u.branch).2
    (h ▸ hi),F.leaves_sub hi⟩,?_⟩
  intro i hi j hj
  obtain ⟨ne,ht⟩ := mem_erase.mp hi
  exact mem_erase.mpr ⟨fun eq => ne (Tree.root_ne u.root ht (eq ▸ hj)),F.sub _ ht hj⟩

def tree (u : Unfold F y z) := u.keep.prune

theorem inside (hi : i ∈ F.C z) : i ∈ u.tree.R := by
  have v := F.roots u.root
  have hr : i ∈ F.I.erase z := mem_erase.mpr ⟨Tree.child_ne v hi,F.kids _ v hi⟩
  exact Tree.mem_frontier.mpr ⟨hr,.inr (by rw [Tree.parent_eq v hi]; exact notMem_erase z F.I)⟩

theorem old (hi : i ∈ F.R) (ne : i ≠ z) : i ∈ u.tree.R :=
  u.keep.root (mem_erase.mpr ⟨ne,F.roots hi⟩) hi

theorem roots : u.tree.R = F.R.erase z ∪ F.C z := by
  ext i
  constructor
  · intro hi
    obtain ⟨h,r⟩ := Tree.mem_frontier.mp hi
    obtain ⟨ne,hm⟩ := mem_erase.mp h
    by_cases old : i ∈ F.R
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,old⟩)
    obtain ⟨hj,t⟩ := Tree.up hm old
    have eq : F.parent i = z := by_contra fun no =>
      (r.resolve_left old) (mem_erase.mpr ⟨no,hj⟩)
    exact mem_union_right _ (eq ▸ t)
  · intro hi
    rcases mem_union.mp hi with h|h
    · exact u.old (mem_erase.mp h).2 (mem_erase.mp h).1
    · exact u.inside h

theorem dis : Disjoint F.R (F.C z) := disjoint_left.mpr fun _ hr hi =>
  Tree.nonroot (F.roots u.root) hi hr

theorem old_top (hi : i ∈ F.I) (ne : F.top i ≠ z) : u.tree.top i = F.top i :=
  Tree.top_eq (u.old (Tree.index hi) ne) (Tree.located hi)

theorem new_top (hi : i ∈ u.tree.I) (e : F.top i = z) : u.tree.top i ∈ F.C z := by
  have h := Tree.index hi
  rw [u.roots] at h
  apply (mem_union.mp h).resolve_left
  intro ht
  obtain ⟨ne,hr⟩ := mem_erase.mp ht
  exact ne ((Tree.own hr).symm.trans ((u.keep.top hi).trans e))

theorem charge_eq (g : Ends) (e : ℕ) : charge u.tree g y e = charge F g y e :=
  u.keep.charge_eq g y (fun i hi h =>
    (by_contra (fun ne => h (mem_erase.mpr ⟨ne,hi⟩)) : i = z) ▸ u.zero) e

theorem height (v : ℕ) : u.tree.height y v = F.height y v := by
  rw [Tree.height_eq,Tree.height_eq]
  exact sum_subset u.keep.small fun i hi h => by
    have eq : i = z := by_contra fun ne => h (mem_erase.mpr ⟨ne,hi⟩)
    subst i; simp [u.zero]

theorem sound (h : Sound F G K y) : Sound u.tree G K y := by
  have a := h.restrict u.keep
  refine ⟨a,⟨a.leaves,a.odd,?_,?_⟩,?_⟩
  · intro i hi
    rw [tree,Tree.Keep.prune_branch] at hi
    exact h.dual.sign _ (mem_inter.mp hi).2
  · intro e he
    rw [u.charge_eq]; exact h.dual.feasible _ he
  · intro e he
    rw [Tight,u.charge_eq]
    obtain ⟨i,hi,w⟩ := mem_links.mp he
    rw [tree,Tree.Keep.prune_branch] at hi
    exact h.links_ok _ (mem_links.mpr ⟨_,(mem_inter.mp hi).2,w⟩)

theorem edges (G : Network) : (board u.tree G y).E = (board F G y).E := by
  ext e; simp only [mem_board,Tight,u.charge_eq]

theorem reveal (h : Design F G K) : Reveal (board F G y) (board u.tree G y) (F.C z) z := by
  refine ⟨u.roots,u.dis,?_⟩
  intro i e j w a b
  have m := w.mem
  rw [←u.edges] at m
  exact ⟨u.old w.left a,u.old w.right b,w.ne,m,
    Tree.upper_joins (u.old w.left a) (u.old w.right b)
      (let b := h.ends (board_sub _ _ _ w.mem)
       show joinsBelow F G.toEnds i e j from Tree.below_of_upper b.1 b.2 w.edge)⟩


theorem route (h : Sound F G K y) : Ring (Arc (board u.tree G y)) (F.C z) (K z) := by
  have c := h.cycle z u.branch
  apply c.change
  intro a ha e he b hb t
  have w : e ∈ links F K := mem_links.mpr ⟨z,u.branch,mem_support.mpr he⟩
  have mem : e ∈ (board u.tree G y).E := by
    rw [u.edges]; exact mem_board.mpr ⟨h.valid w,h.links_ok _ w⟩
  have ne : a ≠ b := by
    have hg := (Tree.lower_edge (F.roots u.root) (h.between u.branch (mem_support.mpr he))).2.2.2.2
    have edge := Tree.lower_joins (g:=G.toEnds) (F.roots u.root) ha hb t
    rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hg
    · exact Ne.symm hg
  exact ⟨u.inside ha,u.inside hb,ne,mem,Tree.upper_joins (u.inside ha) (u.inside hb) t⟩

theorem transfer (h : Design F G K) (w : Arc (board F G y) i e z) :
    ∃ j ∈ F.C z, Arc (board u.tree G y) i e j := by
  have m := w.mem
  have he := board_sub _ _ _ m
  rw [←u.edges] at m
  have tips := G.bounds _ he
  rw [←h.leaves] at tips
  have ix := u.old w.left w.ne
  have step {a b : ℕ} (ha : a ∈ F.leaves) (hb : b ∈ F.leaves) (h1 : F.top a = i) (h2 : F.top b = z) :
      u.tree.top a = i ∧ u.tree.top b ∈ F.C z :=
    ⟨(u.old_top (F.leaves_sub ha) (h1.symm ▸ w.ne)).trans h1,u.new_top (u.keep.tips hb) h2⟩
  rcases w.edge with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨eq,t⟩ := step tips.1 tips.2 ha hb
    exact ⟨_,t,ix,u.inside t,fun e => disjoint_left.mp u.dis w.left (e.symm ▸ t),m,.inl ⟨eq,rfl⟩⟩
  · obtain ⟨eq,t⟩ := step tips.2 tips.1 ha hb
    exact ⟨_,t,ix,u.inside t,fun e => disjoint_left.mp u.dis w.left (e.symm ▸ t),m,.inr ⟨eq,rfl⟩⟩

theorem redirect (h : Design F G K) (w : Arc (board F G y) i e z)
    (eq : j = u.tree.top (G.a e)+u.tree.top (G.b e)-i) :
    j ∈ F.C z ∧ Arc (board u.tree G y) i e j := by
  obtain ⟨a,ha,t⟩ := u.transfer h w
  rw [eq.trans t.other]; exact ⟨ha,t⟩

theorem saved (h : Scene F G K y s d) (w : Hop (board F G y) s i z f e k)
    (ea : a = u.tree.top (G.a e)+u.tree.top (G.b e)-k)
    (eb : b = u.tree.top (G.a f)+u.tree.top (G.b f)-i)
    (child : t i = out b) (data : Written t (P.arrange e b f a (K z)))
    (stay : ∀ x ∈ F.R, x ≠ z → x ≠ i → t x = s x) :
    Scene u.tree G K y t d := by
  obtain ⟨ha,atA⟩ := u.redirect h.toDesign w.leave.symm ea
  obtain ⟨hb,atB⟩ := u.redirect h.toDesign w.enter eb
  exact ⟨u.sound h.toSound,Opened.legal ⟨u.reveal h.toDesign,w,side_spec (u.route h.toSound) ha hb,
    atA.symm,atB,child,data,stay⟩ h.legal⟩


end Unfold
end
end GM.Search

