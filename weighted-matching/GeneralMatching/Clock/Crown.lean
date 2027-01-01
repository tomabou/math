import GeneralMatching.Clock.Limit

/-! 新しい外側の根を加える。価格ゼロから始めるため、全辺の負担額は不変。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}
variable {F H : Tree} {G : Network} {K L : Cycles} {y y' : ℕ → ℝ} {δ τ : ℝ} {M : List ℕ}

variable {l : Ports}

structure Crown (F : Tree) (G : Network) (y : ℕ → ℝ) (S : Nodes) (z : ℕ) (l : Ports) : Prop where
  ring : Ring (Arc (board F G y)) S l
  sub : S ⊆ F.R
  fresh : z ∉ F.I

def makeCycle (K : Cycles) (z : ℕ) (l : Ports) : Cycles := fun i => if i = z then l else K i

namespace Crown

variable (c : Crown F G y S z l)
include c

theorem new : z ∉ F.R := fun h => c.fresh (F.roots h)

theorem split : Parts F.R (insert z (F.R \ S)) (fun i => if i = z then S else {i}) := by
  apply Parts.members
  · intro i hi
    split
    · exact c.sub
    · next ne => exact singleton_subset_iff.mpr (mem_sdiff.mp ((mem_insert.mp hi).resolve_left ne)).1
  · intro i hi
    by_cases h : i ∈ S
    · exact ⟨z,mem_insert_self ..,by simpa⟩
    · exact ⟨i,mem_insert_of_mem (mem_sdiff.mpr ⟨hi,h⟩),by
        rw [if_neg (fun e : i = z => c.new (e ▸ hi))]; exact mem_singleton_self _⟩
  · intro i hi j hj v hv hw
    by_cases a : i = z <;> by_cases b : j = z
    · exact a.trans b.symm
    · simp only [a,if_true,if_neg b,mem_singleton] at hv hw
      exact ((mem_sdiff.mp ((mem_insert.mp hj).resolve_left b)).2 (hw ▸ hv)).elim
    · simp only [b,if_true,if_neg a,mem_singleton] at hv hw
      exact ((mem_sdiff.mp ((mem_insert.mp hi).resolve_left a)).2 (hv ▸ hw)).elim
    · rw [if_neg a,mem_singleton] at hv
      rw [if_neg b,mem_singleton] at hw
      exact hv.symm.trans hw

omit c in
theorem alone (hi : i ∈ insert z (F.R \ S)) (ne : i ∉ F.I) : i = z :=
  (mem_insert.mp hi).resolve_right fun h => ne (F.roots (mem_sdiff.mp h).1)

def fold (c : Crown F G y S z l) : F.Fold where
  B := insert z (F.R \ S)
  block i := if i = z then S else {i}
  parts := c.split
  single := fun i _ hi => if_neg fun eq : i = z => c.fresh (eq ▸ hi)
  odd := by
    intro i hi ne
    rw [if_pos (alone hi ne),c.ring.card]
    exact Nat.odd_iff.mpr c.ring.odd
  large := by
    intro i hi ne
    rw [if_pos (alone hi ne),c.ring.card]; exact c.ring.size

theorem extra : c.fold.fresh = {z} := by
  ext i
  rw [Tree.Fold.fresh,mem_sdiff,mem_singleton]
  exact ⟨fun t => alone t.1 t.2,by rintro rfl; exact ⟨mem_insert_self ..,c.fresh⟩⟩

theorem nodes : c.fold.grow.I = insert z F.I := by
  change F.I ∪ insert z (F.R \ S) = _
  rw [union_insert,union_eq_left.mpr (sdiff_subset.trans F.roots)]

theorem children : c.fold.grow.C z = S := by
  change c.fold.children z = _
  rw [Tree.Fold.children,if_neg c.fresh]
  exact if_pos rfl

theorem group (hi : i ∈ F.R) : c.fold.group i = joinTo S z i := by
  rw [joinTo]
  split
  · exact c.fold.group_eq (mem_insert_self ..) (by change i ∈ if z = z then S else {z}; simpa)
  · rename_i no
    have h : i ∈ c.fold.B := mem_insert_of_mem (mem_sdiff.mpr ⟨hi,no⟩)
    exact c.fold.group_eq h (by rw [c.fold.single _ h (F.roots hi)]; exact mem_singleton_self _)

theorem top (hi : i ∈ F.I) : c.fold.grow.top i = joinTo S z (F.top i) :=
  (c.fold.at_node hi).trans (c.group (Tree.index hi))

theorem contract (K : Cycles) :
    Contract G K (board F G y).E c.fold (makeCycle K z l) := by
  refine ⟨fun i hi => if_neg fun eq : i = z => c.fresh (eq ▸ hi),?_,?_⟩
  · intro i hi
    rw [c.extra,mem_singleton] at hi
    subst i
    rw [makeCycle,if_pos rfl]
    have same : c.fold.block z = S := if_pos rfl
    rw [same]; exact c.ring.change fun _ _ _ _ _ _ h => h.edge
  · intro i hi e he
    rw [c.extra,mem_singleton] at hi
    subst i
    rw [mem_support,makeCycle,if_pos rfl] at he
    obtain ⟨_,_,_,_,_,a⟩ := c.ring.link he
    exact a.mem

theorem sound (h : Sound F G K y) : Sound c.fold.grow G (makeCycle K z l) (slice F.I y) := by
  have v := c.contract K
  have a := v.design h.toDesign (board_sub ..)
  refine ⟨a,⟨a.leaves,a.odd,?_,?_⟩,?_⟩
  · intro i hi
    rw [c.fold.branch] at hi
    rcases mem_union.mp hi with hi|hi
    · rw [slice,if_pos (F.branch_sub hi)]; exact h.dual.sign _ hi
    rw [slice,if_neg (mem_sdiff.mp hi).2]
  · intro e he
    rw [c.fold.charge]; exact h.dual.feasible _ he
  · intro e he
    rw [Tight,c.fold.charge]
    exact (mem_used.mp (v.uses he)).elim (fun w => (mem_board.mp w).2) (h.links_ok e)


theorem height (v : ℕ) : c.fold.grow.height (slice F.I y) v = F.height y v := by
  rw [Tree.height_eq,Tree.height_eq]
  apply Eq.trans (sum_subset c.fold.subset (f:=fun i =>
    if v ∈ c.fold.grow.D i then slice F.I y i else 0) (by
      intro a _ ha; simp [slice,ha])).symm
  exact sum_congr rfl fun i hi => by
    rw [show c.fold.grow.D i = _ from c.fold.downeq hi,slice,if_pos hi]

theorem merge (h : Design F G K) :
    Merge (board F G y) (board c.fold.grow G (slice F.I y)) S z := by
  refine ⟨rfl,c.sub,c.new,?_⟩
  intro i e j w ne
  obtain ⟨he,tight⟩ := mem_board.mp w.mem
  have root {u : ℕ} (hu : u ∈ F.R) : joinTo S z u ∈ c.fold.grow.R := by
    rw [←c.group hu]; exact (c.fold.member hu).1
  refine ⟨root w.left,root w.right,ne,mem_board.mpr ⟨he,?_⟩,?_⟩
  · rw [Tight,c.fold.charge]; exact tight
  · have r := w.edge.rename (joinTo S z)
    simp only [board_g,upper,Ends.rename,Ends.joins,Function.comp_apply,c.top (h.ends he).1,
      c.top (h.ends he).2] at r ⊢
    exact r

theorem saved {p q : Road} (h : Scene F G K y s d) (m : Pivot (board F G y) s i j a a p q)
    (eq : S = circle a p q) (new : t z = s a) (keep : ∀ x ∈ F.R, x ∉ S → t x = s x) :
    Scene c.fold.grow G (makeCycle K z l) (slice F.I y) t d := by
  subst S
  exact ⟨c.sound h.toSound,
    Merged.legal ⟨c.merge h.toDesign,m.shrink h.legal.toForest,m.starter,new,keep⟩ h.legal⟩


end Crown
end
end GM.Search

