import FastLDMI.Blocking.Route.Recovery

/-! Exact correspondence between retained physical rows and
live positions that are outside the used bands. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms Arms.Dag Arms.TF Polar
open scoped symmDiff Matrix
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {h : V → V} {B C : Matrix V V K} {f g x y z : V → K}
  {s t u q D F U N : Finset V} {p r a b j l : V}
  {E E' : List (Arms.Slot V K)}
variable {I : Type} [Fintype I] [LinearOrder I]
  {A : I → I → K} {S L P Q R W : Finset I}
  {v : I → V → K} {d : I → Finset V} {tgt left right : I → K}
  {i k m n c e : I} {X Y : Band I V K} {G H J : List (Band I V K)}
variable {src : I → V}
variable {own : I → Band I V K} {Z : I → I → K}

open Arms.Restore



open scoped Classical
def openKeys (A Z : I → I → K) (S L P : Finset I)
    (own : I → Band I V K) (G : List (Band I V K)) :=
  (keySet own G (P \ S) \ (P \ S)).filter
    (fun i => ∃ j ∈ (own i).via, Live A Z S L P j)

omit [Fintype V] [DecidableEq V] in
theorem openings (t : m ∈ (openKeys A Z S L P own G)) :
    m ∈ keySet own G (P \ S) ∧ m ∉ P \ S ∧ ∃ j ∈ (own m).via, Live A Z S L P j :=
  ⟨(mem_sdiff.mp (mem_filter.mp t).1).1,
   (mem_sdiff.mp (mem_filter.mp t).1).2,(mem_filter.mp t).2⟩

namespace Picked
variable (w : Picked h B s p r G v d src own A S L left right P i k)
include w


theorem via_row (g : X ∈ G) (v : n ∈ X.via) :
    rowAt S src own n = X.site.pivot := by
  rw [rowAt,if_neg (mem_sdiff.mp (w.members _ g v)).2,
    w.owner _ g _ (Band.mem v)]

theorem separate_via (t : n ∈ keySet own G (P \ S))
    (u : m ∈ keySet own G (P \ S)) (a : c ∈ (own n).via) (b : c ∈ (own m).via) :
    n = m :=
  w.inject w.best t u ((w.owner _ (w.key t) _ (Band.mem a)).symm.trans
    (w.owner _ (w.key u) _ (Band.mem b)))

theorem safe_terminal (a : n ∈ S \ P) :
    src n ∉ pivotMask S P d src p r i k := by
  have q := mem_sdiff.mp a
  intro e
  have m := (mem_union.mp (w.cut.domain e)).resolve_right (w.outside _ q.1)
  rcases mem_insert.mp m with h|h
  · rw [w.unique _ q.1 _ w.source₁ h] at q
    exact q.2 (mem_inter.mp (show i ∈ P ∩ S by simp [w.terms])).1
  rw [w.unique _ q.1 _ w.source₂ (mem_singleton.mp h)] at q
  exact q.2 (mem_inter.mp (show k ∈ P ∩ S by simp [w.terms])).1

theorem safe_input (j : l ∈ (Arms.Restore.rows (indexSites own) (openKeys A Z S L P own G) ((S \ P).image src))) :
    l ∉ (pivotMask S P d src p r i k) ∧ ∃ n, Live A Z S L P n ∧
      (∀ m ∈ P \ S, n ∉ (own m).via) ∧ rowAt S src own n = l := by
  rcases mem_union.mp j with t|t
  · obtain ⟨n,a,rfl⟩ := mem_image.mp t
    have q := mem_sdiff.mp a
    exact ⟨w.safe_terminal a,n,.source (w.start q.1) q.1 q.2,
      fun _ b e => (mem_sdiff.mp (w.members _ (w.area b) e)).2 q.1,if_pos q.1⟩
  obtain ⟨m,a,rfl⟩ := mem_image.mp t
  obtain ⟨k,u,n,b,r⟩ := openings a
  refine ⟨(mem_sdiff.mp ((w.cut.old k u).untouched (w.member (w.key k)).1.mem)).2,
    n,r,?_,w.via_row (w.key k) b⟩
  intro c q z
  exact u ((w.separate_via (w.cut.via q) k z b) ▸ q)

theorem physical (q : Projection B C (pivotMask S P d src p r i k) (heads B (pivotMask S P d src p r i k) {p,r} (indexSites own) (P \ S))) (j : l ∈ (Arms.Restore.rows (indexSites own) (openKeys A Z S L P own G) ((S \ P).image src))) :
    ∃ n y, Live A Z S L P n ∧ (∀ m ∈ P \ S, n ∉ (own m).via) ∧
      rowAt S src own n = l ∧
      Projected B C (pivotMask S P d src p r i k) (Star.unitVec K (rowAt S src own n)) y := by
  obtain ⟨a,n,r,b,t⟩ := w.safe_input j
  subst l
  obtain ⟨y,z⟩ := q.project (Star.unitVec K (rowAt S src own n)) (fun l p => by
    have v : l ≠ rowAt S src own n := fun e => a (e ▸ p)
    simp [v])
  exact ⟨n,y,r,b,rfl,z⟩

end Picked
end
end FastLDMI.Blocking.Route
