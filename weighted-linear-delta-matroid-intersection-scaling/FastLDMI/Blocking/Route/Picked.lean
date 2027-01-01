import FastLDMI.Blocking.Route.Adjacent

/-! Naming the pivot, its chosen bands and its root coordinates. -/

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


def pivotMask (S P : Finset I) (d : I → Finset V) (src : I → V)
    (p r : V) (i k : I) := {src i,src k} ∪ mark d S P p r

structure Picked (h : V → V) (B : Matrix V V K) (s : Finset V) (p r : V)
    (G : List (Band I V K)) (v : I → V → K) (d : I → Finset V)
    (src : I → V) (own : I → Band I V K) (A : I → I → K)
    (S L : Finset I) (left right : I → K) (P : Finset I) (i k : I) : Prop
    extends Linked h B s p r G v d src own A S L left right where
  best : Best A S L P left right
  terms : P ∩ S = {i,k}
  two : i ≠ k

namespace Picked
variable (w : Picked h B s p r G v d src own A S L left right P i k)
include w


theorem source₁ : i ∈ S := (mem_inter.mp (show i ∈ P ∩ S by simp [w.terms])).2
theorem source₂ : k ∈ S := (mem_inter.mp (show k ∈ P ∩ S by simp [w.terms])).2

theorem different : src k ≠ src i := w.distinct w.source₁ w.source₂ w.two

theorem singles : Disjoint s ({src i,src k} : Finset V) := by
  refine disjoint_right.mpr fun j n => ?_
  rcases mem_insert.mp n with rfl|e
  · exact w.outside _ w.source₁
  rw [mem_singleton.mp e]
  exact w.outside _ w.source₂

theorem result : Peak h B s p r (src i) (src k) (mark d S P p r) :=
  w.peak w.best w.terms w.two

theorem reg : Reg B (pivotMask S P d src p r i k) := w.result.1.2.2.2

theorem clean_after (o : Alt C) (g : Pivot B (pivotMask S P d src p r i k) C) :
    Clean h C (s \ pivotMask S P d src p r i k) :=
  w.result.clean w.clean (w.outside _ w.source₁) (w.outside _ w.source₂) o g

theorem position (m : n ∈ P \ S) : n ∈ (own n).via := (w.used w.best m).2

theorem area (m : n ∈ P \ S) : own n ∈ G := (w.used w.best m).1

theorem held (m : n ∈ P \ S) :
    Packet h (own n).site.zone (d n) :=
  (w.ready _ (w.area m)).real _ (w.position m)

theorem key (m : n ∈ keySet own G (P \ S)) : own n ∈ G := w.Key w.best m

theorem distinct_site (u : n ∈ keySet own G (P \ S)) (v : m ∈ keySet own G (P \ S))
    (g : n ≠ m) : own n ≠ own m :=
  fun e => g (w.inject w.best u v e)

theorem chosen (m : n ∈ keySet own G (P \ S)) (e : n ∈ P \ S) :
    selected (pivotMask S P d src p r i k) (indexSites own n) = d n := by
  ext a
  refine ⟨fun l => ?_,fun l => mem_inter.mpr ⟨(w.held e).sub l,mem_union_right _
    (mem_union_left _ (mem_biUnion.mpr ⟨n,e,l⟩))⟩⟩
  obtain ⟨u,y⟩ := mem_inter.mp l
  obtain ⟨_,r,t⟩ := w.member (w.area e)
  have b := (mem_union.mp y).resolve_left (disjoint_left.mp w.singles (r u))
  obtain ⟨j,o,x⟩ := mem_biUnion.mp ((mem_union.mp b).resolve_right (disjoint_left.mp t u))
  have g : n = j := by_contra (fun z =>
    disjoint_left.mp (w.apart (w.key m) (w.area o)
      (w.distinct_site m (mem_union_left _ o) z)) u ((w.held o).sub x))
  exact g.symm ▸ x

theorem touched (m : n ∈ keySet own G (P \ S)) :
    n ∈ P \ S ↔
      (selected (pivotMask S P d src p r i k) (indexSites own n)).Nonempty := by
  constructor
  · intro e;rw [w.chosen m e];exact (w.held e).nonempty
  rintro ⟨a,l⟩
  obtain ⟨u,y⟩ := mem_inter.mp l
  obtain ⟨_,r,t⟩ := w.member (w.key m)
  have b := (mem_union.mp y).resolve_left (disjoint_left.mp w.singles (r u))
  obtain ⟨j,o,x⟩ := mem_biUnion.mp ((mem_union.mp b).resolve_right (disjoint_left.mp t u))
  have g : n = j := by_contra (fun z =>
    disjoint_left.mp (w.apart (w.key m) (w.area o)
      (w.distinct_site m (mem_union_left _ o) z)) u ((w.held o).sub x))
  exact g.symm ▸ o

end Picked
end
end FastLDMI.Blocking.Route
