import FastLDMI.Blocking.Route.Edges

/-! After a success the surviving old bands need no new flags.
Independent reopened residues can be appended in any order. -/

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



def region (G : List (Band I V K)) : Finset V :=
  G.foldr (fun X z => X.site.zone ∪ z) ∅

omit [Fintype V] [Fintype I] [LinearOrder I] [Field K] in
theorem region_iff : l ∈ region G ↔ ∃ X ∈ G, l ∈ X.site.zone := by
  induction G with
  | nil => simp [region]
  | cons X G ih =>
    change l ∈ X.site.zone ∪ region G ↔ _
    rw [mem_union,ih]
    simp

omit [Fintype I] in
theorem march_of (a : Aligned H)
    (act : ∀ X ∈ H, X.site.Active h C)
    (edge : ∀ X ∈ H, ∀ Y ∈ H, Before X Y →
      Cross C X.site.zone Y.site.zone X.site.normal (C X.site.pivot)) :
    March h C (region H) (sites H) ∅ := by
  induction H with
  | nil => exact March.nil ∅
  | cons X G ih =>
    have f (Y) (l : Y ∈ G) := edge X (.head _) Y (.tail _ l) (a.cons.1 _ l)
    refine .cons (act X (.head _)) (t:=region G) rfl ?_ (ih a.cons.2
      (fun Y l => act _ (.tail _ l)) (fun Y l Z m => edge _ (.tail _ l) _ (.tail _ m)))
    constructor
    · apply disjoint_left.mpr
      intro j k p
      obtain ⟨Y,l,v⟩ := region_iff.mp p
      exact disjoint_left.mp (f Y l).disjoint k v
    intro i k j p
    obtain ⟨Y,l,v⟩ := region_iff.mp p
    exact (f Y l).entries i k j v

namespace Picked
variable (w : Picked h B s p r G v d src own A S L left right P i k)
include w


theorem zone :
    region (remain A Z S L P own G) = (keep (indexSites own) (openKeys A Z S L P own G)) := by
  ext l
  rw [region_iff,keep,mem_biUnion]
  constructor
  · rintro ⟨X,x,p⟩
    obtain ⟨i,m,rfl⟩ := w.open_iff.mp x
    exact ⟨i,m,p⟩
  rintro ⟨i,m,p⟩
  exact ⟨_,w.open_iff.mpr ⟨_,m,rfl⟩,p⟩

theorem aligned : Aligned (remain A Z S L P own G) :=
  List.Pairwise.filter _ w.align

theorem renew (o : Alt C) (g : Pivot B (pivotMask S P d src p r i k) C)
    (j : X ∈ (remain A Z S L P own G)) :
    ∃ n, ∃ F : TF.Book V K n, ∃ pos, Place F v d X pos ∧ F.Rule h C X.site := by
  obtain ⟨i,m,rfl⟩ := w.open_iff.mp j
  obtain ⟨t,u,_⟩ := openings m
  obtain ⟨n,F,pos,z,a⟩ := w.flag _ (w.key t)
  exact ⟨n,F,pos,z,a.congr o (w.stable o g t u)⟩

theorem ready_again (o : Alt C) (g : Pivot B (pivotMask S P d src p r i k) C) :
    TF.Ready h C v d (remain A Z S L P own G) := by
  intro X m
  obtain ⟨_,_,_,k,r⟩ := w.renew o g m
  exact k.inlet r

theorem retained (o : Alt C) (g : Pivot B (pivotMask S P d src p r i k) C)
    (e : Dual A S P left right Z) :
    March h C (keep (indexSites own) (openKeys A Z S L P own G)) (sites (remain A Z S L P own G)) ∅ := by
  rw [←w.zone]
  apply march_of w.aligned
  · intro X k
    obtain ⟨i,m,rfl⟩ := w.open_iff.mp k
    exact w.active o g m
  intro X k Y l
  obtain ⟨i,m,rfl⟩ := w.open_iff.mp k
  obtain ⟨j,n,rfl⟩ := w.open_iff.mp l
  exact w.preserve_order o g e m n

theorem combined {res : I → Finset V} {Q : List I} {E : I → List (Arms.Site V K)}
    (o : Alt C) (g : Pivot B (pivotMask S P d src p r i k) C)
    (e : Dual A S P left right Z)
    (load₀ : ∀ m ∈ P \ S, Surveyed h C (pivotMask S P d src p r i k) (indexSites own m)
      (wire B (indexSites own m) (d m)) (res m))
    (u : Q.Nodup) (a : Q.toFinset = P \ S)
    (r : ∀ i ∈ P \ S, March h C (res i) (E i) ∅) :
    March h C ((keep (indexSites own) (openKeys A Z S L P own G)) ∪ (P \ S).biUnion res)
      (sites (remain A Z S L P own G) ++ Q.flatMap E) ∅ := by
  apply (w.retain o g e load₀).append (w.retained o g e) _ u a r
  intro X m
  obtain ⟨Y,b,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,j,rfl⟩ := w.open_iff.mp b
  exact ⟨i,j,rfl⟩

end Picked
end
end FastLDMI.Blocking.Route
