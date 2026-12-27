import GeneralMatching.Walk.CloseColor

/-! 新しい外側の葉は、閉路上でまだ外側でなかった根の下にある。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section

def cold (s : Paint) (S : Nodes) := S.filter fun i => ¬Outer s i
def newly (F : Tree) (s : Paint) (S : Nodes) := (cold s S).biUnion F.tips

def chooseRoots (outside : Bool) (n : ℕ) (h : Cards) (l : List ℕ) :=
  l.filter fun i => decide ((!(label n h i).1.isSome) = outside)

variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l : List ℕ}
variable {h h' : Cards} {c : Ports}

theorem choose_cold (a : Aligned n F s y τ g h) (sub : S ⊆ F.R) (cat : Catalog S id l) :
    Catalog (cold s S) id (chooseRoots false n h l) := by
  apply cat.mask (filter_subset ..)
  intro i hi; simp [a.color (sub hi),hi,Outer]
  cases (s i).1 <;> simp

theorem choose_lit (a : Aligned n F s y τ g h) (sub : S ⊆ F.R) (cat : Catalog S id l) :
    Catalog (S.filter (Outer s)) id (chooseRoots true n h l) := by
  apply cat.mask (filter_subset ..)
  intro i hi; simp [a.color (sub hi),hi,Outer]

theorem tips_mem (sub : S ⊆ F.R) :
    v ∈ S.biUnion F.tips ↔ v ∈ F.leaves ∧ F.top v ∈ S := by
  constructor
  · intro hv
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    have eq := (atRoot (sub hi)).mp hv
    exact ⟨eq.1,eq.2.symm ▸ hi⟩
  · rintro ⟨hv,hi⟩
    exact mem_biUnion.mpr ⟨_,hi,(atRoot (sub hi)).mpr ⟨hv,rfl⟩⟩

namespace Sealed
variable (p : Sealed n F s y τ g h h' S z k) (r : Crown F G y S z c)
include p r

theorem light_iff (hi : i ∈ F.I) :
    seen r.fold.grow (updated r.fold.grow s n h') i ↔ F.top i ∈ S ∨ seen F s i := by
  rw [seen,r.top hi,joinTo]
  by_cases a : F.top i ∈ S
  · rw [if_pos a]; exact iff_of_true (p.outside r) (.inl a)
  rw [if_neg a,or_iff_right a,Outer,(p.same_root r (Tree.index hi) a).1]; rfl

theorem spread : Spread F s r.fold.grow (updated r.fold.grow s n h') (newly F s S) := by
  refine ⟨r.fold.leaves,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := mem_lit.mp hi
    exact mem_lit.mpr ⟨r.fold.leaves.symm ▸ a,(p.light_iff r (F.leaves_sub a)).mpr (.inr b)⟩
  · ext i
    have sub : cold s S ⊆ F.R := (filter_subset ..).trans r.sub
    rw [newly,tips_mem sub,cold,mem_filter,mem_sdiff,mem_lit,mem_lit,r.fold.leaves]
    by_cases l : i ∈ F.leaves
    · rw [p.light_iff r (F.leaves_sub l)]
      unfold seen; tauto
    simp [l]
  · intro v hv u hu e
    rw [r.top (F.leaves_sub (mem_lit.mp hv).1),r.top (F.leaves_sub (mem_lit.mp hu).1),e]

theorem shrinks : Shrinks F s r.fold.grow (updated r.fold.grow s n h') := by
  have sub : hidden r.fold.grow (updated r.fold.grow s n h') ⊆ hidden F s := by
    intro i hi
    obtain ⟨b,no⟩ := mem_hidden.mp hi
    rw [r.nodes] at b
    rcases mem_insert.mp b with eq|b
    · subst i; rw [seen,Tree.own (show z ∈ r.fold.grow.R from mem_insert_self ..)] at no
      exact (no (p.outside r)).elim
    exact mem_hidden.mpr ⟨b,fun o => no ((p.light_iff r b).mpr (.inr o))⟩
  exact ⟨sub,fun _ hi => r.fold.child_eq (hidden_sub _ _ (sub hi))⟩

theorem bridge :
    Bridge F s y g r.fold.grow (updated r.fold.grow s n h') (slice F.I y)
      (intercept n h') τ (newly F s S) := by
  refine ⟨p.spread r,r.height,?_⟩
  intro v hv no
  rw [r.fold.leaves] at hv
  have node := F.leaves_sub hv
  have a : F.top v ∉ S := fun t => no ((p.light_iff r node).mpr (.inl t))
  obtain ⟨col,b⟩ := p.same_root r (Tree.index node) a
  rw [shift,shift,r.top node,joinTo,if_neg a,b,←speed_eq,col,speed_eq]

theorem keeps (ne : i ≠ z) (no : i ∉ S) :
    Unchanged F s y g r.fold.grow (updated r.fold.grow s n h') (slice F.I y) (intercept n h') i := by
  refine ⟨?_,fun hi => ?_⟩
  · change i ∈ F.R ↔ i ∈ insert z (F.R \ S)
    simp [ne,no]
  obtain ⟨col,b⟩ := p.same_root r hi no
  exact ⟨r.fold.tips (F.roots hi),col,if_pos (F.roots hi),b⟩

end Sealed
end
end GM.Walk

