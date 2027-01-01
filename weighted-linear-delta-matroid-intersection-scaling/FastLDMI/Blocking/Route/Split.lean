import FastLDMI.Blocking.Route.Picked

/-! A regular successful pivot has the support and separation facts
required for the physical restart. A failed target is permanently
excluded in all regular extensions. -/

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


namespace Picked
variable (w : Picked h B s p r G v d src own A S L left right P i k)
include w


theorem packet (e : n ∈ P \ S) : Used h B (own n).site (d n) := by
  obtain ⟨_,F,pos,a,b⟩ := w.flag _ (w.area e)
  obtain ⟨q,t⟩ := (a.exact n).mp (w.position e)
  have s := (a.sel q).symm.trans (congrArg d t)
  obtain ⟨r,g⟩ := b.usable q
  exact ⟨w.held e,r,s ▸ (b.first _ _ g).1.2⟩

theorem network :
    Network h B s (indexSites own) (keySet own G (P \ S)) where
  clean := w.clean
  sub _ m := (w.member (w.key m)).2.1
  active _ m := (w.member (w.key m)).1
  disjoint _ m _ n e := w.apart (w.key m) (w.key n) (w.distinct_site m n e)
  orth _ m _ n e := w.orth (w.key m) (w.key n) (w.distinct_site m n e)

theorem cut : Cut h B s (pivotMask S P d src p r i k) {src i,src k} {p,r}
    (indexSites own) (keySet own G (P \ S)) (P \ S) where
  toNetwork := w.network
  last := w.last.sub
  full a m := by
    rcases parts w.chain m with p|⟨Y,y,u⟩
    · exact mem_union_left _ p
    obtain ⟨j,n,o⟩ := w.repr w.best y
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,n,by unfold indexSites;rw [o];exact u⟩)
  domain := union_subset_union Subset.rfl w.result.1.1
  sep := w.singles
  count := by simp [w.different.symm,w.ne.symm]
  ends := by
    intro a x b y
    simp only [mem_insert,mem_singleton] at x y
    rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> first | rfl | exact w.pair | exact w.pair.symm
  start := subset_union_left
  finish := subset_union_right.trans subset_union_right
  outside _ m := (w.member (w.key m)).2.2.symm
  close _ m _ n := retreat (closure w.chain (w.key m)) w.clean.alt n
  via := subset_union_left
  touched _ m := w.touched m
  used n e := by rw [w.chosen (mem_union_left _ e) e];exact w.packet e
  regular := w.reg

theorem project (o : Alt C) (g : Pivot B (pivotMask S P d src p r i k) C) :
    Projection B C (pivotMask S P d src p r i k)
      (heads B (pivotMask S P d src p r i k) {p,r} (indexSites own) (P \ S)) := by
  refine from_pivot w.clean.alt o ?_ o g (fun _ _ _ _ => rfl)
  rintro _ ⟨j,rfl⟩
  exact w.cut.independent.1 j

end Picked

theorem Window.missed (w : Window h B s p r G v d src A S L left right)
    (g : ∀ P ⊆ L, ¬Works A S P left right)
    (a : F ⊆ S.image src) (m : t ⊆ s) (n : Whole h t)
    (k : Reg B (F ∪ t)) : p ∉ t := by
  intro x
  have dis : Disjoint s (S.image src) := disjoint_right.mpr fun _ u => by
    obtain ⟨i,y,rfl⟩ := mem_image.mp u
    exact w.outside _ y
  have eq : (F ∪ t) \ (S.image src) = t := by
    rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr a,empty_union,
      sdiff_eq_self_of_disjoint (dis.mono_left m)]
  obtain ⟨i,ai,k,ak,e,t,l⟩ := if_any w.clean dis
    (union_subset (a.trans subset_union_right) (m.trans subset_union_left))
    (by rw [eq];exact n) k (mem_union_right _ x) (w.last.sub (by simp)) w.pair
  obtain ⟨i,b,rfl⟩ := mem_image.mp ai
  obtain ⟨j,c,rfl⟩ := mem_image.mp ak
  obtain ⟨P,m,r⟩ := w.offered b c (fun n => e (congrArg src n)) l
  exact g _ m r

theorem Linked.succeed (w : Linked h B s p r G v d src own A S L left right)
    (o : Best A S L P left right) :
    ∃ i k, Picked h B s p r G v d src own A S L left right P i k := by
  obtain ⟨i,k,n,e⟩ := card_eq_two.mp o.2.1.1
  exact ⟨i,k,w,o,e,n⟩

end
end FastLDMI.Blocking.Route
