import GeneralMatching.Walk.Add

/-! 未到達の対の登録後に外側となる葉はちょうど j の葉である。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section
variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l r : List ℕ}
variable {E : Context} {X : State} {M N : World} {D : Change} {B : Site} {book : Log}

variable {h h' : Cards} {f : ℕ}

namespace Added
variable (p : Added n F s y τ g h h' i j e f)
include p

theorem spread : Spread F s F (updated F s n h') (F.tips j) := by
  refine ⟨rfl,?_,?_,fun _ _ _ _ eq => eq⟩
  · intro v hi
    have a := mem_lit.mp hi
    exact mem_lit.mpr ⟨a.1,p.old a.2⟩
  ext v
  rw [atRoot p.second,mem_sdiff,mem_lit,mem_lit]
  constructor
  · rintro ⟨hv,eq⟩
    rw [seen,seen,eq]
    exact ⟨⟨hv,p.outside⟩,fun a => a.2.ne_far p.mate rfl⟩
  · rintro ⟨⟨hv,x⟩,no⟩
    refine ⟨hv,by_contra fun ne => ?_⟩
    have a : F.top v ≠ i := by
      intro e; rw [seen,e] at x; exact not_outer p.inside x
    rw [seen,Outer,p.keep a ne] at x
    exact no ⟨hv,x⟩

theorem shrinks : Shrinks F s F (updated F s n h') := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro v hv
  obtain ⟨hi,no⟩ := mem_hidden.mp hv
  exact mem_hidden.mpr ⟨hi,fun o => no (p.old o)⟩

theorem bridge : Bridge F s y g F (updated F s n h') y (intercept n h') τ (F.tips j) := by
  refine ⟨p.spread,fun _ => rfl,?_⟩
  intro v hv no
  by_cases a : F.top v = i
  · rw [shift,shift,a]; exact shifted_eq p.one p.first
  have b : F.top v ≠ j := fun eq => no (by rw [seen,eq]; exact p.outside)
  have keep := (p.unchanged a b).same (Tree.index (F.leaves_sub hv))
  rw [shift,shift,keep.2.2.2,←speed_eq,p.keep a b,speed_eq]

end Added

def enter (n : ℕ) (X : State) (i j e f : ℕ) : Change :=
  let B := X.1.2
  let h := enterTable n X.1.1 B.2.1 i j e f
  (((B.1,h,B.2.2),X.2.1.2.1,X.2.2),[i,j],B.2.2,[j])

def entered (n : ℕ) (M : World) (h : Cards) : World :=
  { M with s := updated M.F M.s n h, g := intercept n h }

theorem Good.enter (z : Good E G d X M) (edge : Arc (board M.F G M.y) k e i)
    (wait : Arc (board M.F G M.y) i f j) (left : Outer M.s k)
    (a : M.s i = waitFor f) (b : M.s j = waitFor f) :
    let D := Walk.enter E.1.1 X i j e f
    Shifted E G d X M D (entered E.1.1 M D.1.1.2.1) (M.F.tips j) := by
  have p := enter_table (e:=e) z.ready.card z.ready.sm wait (far_iff.mpr ⟨f,a⟩) (far_iff.mpr ⟨f,b⟩)
  have legal := z.scene.legal.grow edge wait left a b p.li p.lj (fun _ => p.keep)
  refine ⟨⟨⟨z.scene.toSound,legal⟩,{z.ready with card := p.aligned},z.history.grow p.shrinks.sub⟩,
    p.bridge,fun _ a => a,?_,?_,?_,p.shrinks.grow p.spread rfl p.second p.mate p.outside⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact z.ready.sm _ (M.F.roots p.first)
    obtain rfl := List.mem_singleton.mp h
    exact z.ready.sm _ (M.F.roots p.second)
  · intro v _ hv
    exact p.unchanged (fun a => hv (List.mem_cons.mpr (.inl a)))
      (fun b => hv (List.mem_cons.mpr (.inr (List.mem_singleton.mpr b))))
  · exact ⟨M.F,M.K,{j},z.scene.toDesign,z.history.table,singleton_subset_iff.mpr p.second,
      ⟨[j],by simp,by simp,by simp [Walk.enter]⟩,Parts.single ..⟩

end
end GM.Walk

