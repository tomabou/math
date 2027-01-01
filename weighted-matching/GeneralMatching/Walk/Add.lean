import GeneralMatching.Walk.Color

/-! 未到達の対 i,j を交互森に入れる。i は内側、j は外側となる。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section

def enterRows (n : ℕ) (τ : ℝ) (h : Cards) (i j e f : ℕ) : Writes :=
  [(i,move τ (Search.fork e f) (Alarm.read n h i)),(j,move τ (out i) (Alarm.read n h j))]
def enterTable (n : ℕ) (τ : ℝ) (h : Cards) (i j e f : ℕ) :=
  applyAll n h (enterRows n τ h i j e f)

structure Added (n : ℕ) (F : Tree) (s : Paint) (y : ℕ → ℝ) (τ : ℝ) (g : ℕ → ℝ)
    (h h' : Cards) (i j e f : ℕ) : Prop where
  card : Aligned n F s y τ g h
  sm : Peel.Short n F.I
  first : i ∈ F.R
  second : j ∈ F.R
  lost : Far s i
  mate : Far s j
  one : Alarm.read n h' i = active τ (Search.fork e f) (y i) (g i + stride s τ i)
  two : Alarm.read n h' j = active τ (out i) (y j) (g j + stride s τ j)
  same : ∀ v < 2^n, v ≠ i → v ≠ j → Alarm.read n h' v = Alarm.read n h v

variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l r : List ℕ}

variable {h h' : Cards} {f : ℕ}

theorem enter_table (p : Aligned n F s y τ g h) (sm : Peel.Short n F.I)
    (x : Arc (board F G y) i f j) (hi : Far s i) (hj : Far s j) :
    Added n F s y τ g h (enterTable n τ h i j e f) i j e f := by
  have a : i ∈ F.R := x.left
  have b : j ∈ F.R := x.right
  have t : WrittenAt n h (enterRows n τ h i j e f) (enterTable n τ h i j e f) :=
    applyAll_ok (by simp [Trie.Fits,enterRows,sm _ (F.roots a),sm _ (F.roots b)])
      (by simp [enterRows,x.ne])
  refine ⟨p,sm,a,b,hi,hj,?_,?_,fun v hv u w => t.keep v hv (by simp [enterRows,u,w])⟩
  · have eq := t.set _ List.mem_cons_self
    simp only [move,p.price (F.roots a),p.shift a] at eq
    exact eq
  have eq := t.set _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [move,p.price (F.roots b),p.shift b] at eq
  exact eq

namespace Added
variable (p : Added n F s y τ g h h' i j e f)
include p

theorem li : updated F s n h' i = Search.fork e f := updated_eq p.one p.first
theorem lj : updated F s n h' j = out i := updated_eq p.two p.second
theorem inside : Inner (updated F s n h') i := inner_iff.mpr ⟨e,f,p.li⟩
theorem outside : Outer (updated F s n h') j := outer_iff.mpr (.inr ⟨_,p.lj⟩)

theorem keep (a : v ≠ i) (b : v ≠ j) : updated F s n h' v = s v := by
  by_cases hv : v ∈ F.R
  · exact (updated_old p.card (p.same v (p.sm _ (F.roots hv)) a b) hv s hv).1
  exact if_neg hv

theorem old (ho : Outer s v) : Outer (updated F s n h') v := by
  rw [Outer,p.keep (ho.ne_far p.lost) (ho.ne_far p.mate)]; exact ho

theorem unchanged (a : v ≠ i) (b : v ≠ j) :
    Unchanged F s y g F (updated F s n h') y (intercept n h') v :=
  ⟨Iff.rfl,fun hv => ⟨rfl,p.keep a b,rfl,
    (updated_old p.card (p.same v (p.sm _ (F.roots hv)) a b) hv s hv).2⟩⟩

theorem aligned : Aligned n F (updated F s n h') y τ (intercept n h') h' := by
  apply updated_ok
  · intro v hv
    by_cases a : v = i
    · subst v; exact ⟨_,_,p.one⟩
    by_cases b : v = j
    · subst v; exact ⟨_,_,p.two⟩
    exact ⟨_,_,(p.same _ (p.sm _ (F.roots hv)) a b).trans (active_old p.card hv)⟩
  · intro v hv no
    rw [p.same v (p.sm _ hv) (fun a => no (a.symm ▸ p.first)) (fun b => no (b.symm ▸ p.second))]
    exact silent_old p.card hv no
  · intro v hv no
    rw [p.same v hv (fun a => no (a.symm ▸ F.roots p.first)) (fun b => no (b.symm ▸ F.roots p.second))]
    exact p.card.off _ hv no

end Added
end
end GM.Walk

