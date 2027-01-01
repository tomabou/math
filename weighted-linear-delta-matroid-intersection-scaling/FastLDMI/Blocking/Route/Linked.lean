import FastLDMI.Blocking.Route.Interior
import FastLDMI.Blocking.Route.Raised
import FastLDMI.Arms.TF.Place
import FastLDMI.Arms.Restore.Eliminate
import FastLDMI.Arms.Restore.Append

/-! The owner of each position is fixed during the test.
A used band will be indexed by its selected position. A dormant
band has its own auxiliary index, the cap. -/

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


def rowAt (S : Finset I) (src : I → V) (own : I → Band I V K) (j : I) :=
  if j ∈ S then src j else (own j).site.pivot

def link (B : Matrix V V K) (S : Finset I) (src : I → V) (own : I → Band I V K)
    (X : Band I V K) (x : V → K) (j : I) :=
  if j ∈ X.via then 0 else B (rowAt S src own j) ⬝ᵥ x

def indexSites (own : I → Band I V K) (j : I) := (own j).site

open scoped Classical
def keySet (own : I → Band I V K) (G : List (Band I V K)) (P : Finset I) :=
  P ∪ univ.filter (fun i => i = (own i).cap ∧ (own i) ∈ G ∧ Disjoint P (own i).via)

structure Linked (h : V → V) (B : Matrix V V K) (s : Finset V) (p r : V)
    (G : List (Band I V K)) (v : I → V → K) (d : I → Finset V)
    (src : I → V) (own : I → Band I V K) (A : I → I → K)
    (S L : Finset I) (left right : I → K) : Prop
    extends Window h B s p r G v d src A S L left right where
  owner : ∀ X ∈ G, ∀ i ∈ X.full, own i = X
  flag : ∀ X ∈ G, ∃ n, ∃ F : TF.Book V K n, ∃ pos, Place F v d X pos ∧ F.Rule h B X.site
  same : ∀ X ∈ G, ∀ i ∈ X.via, ∀ j ∈ X.via, Same A left right i j
  entry : ∀ X ∈ G, ∀ i ∈ X.via, ∀ j ∈ L, A i j = link B S src own X (v i) j
  first : ∀ j ∈ L, left j = B (rowAt S src own j) p
  second : ∀ j ∈ L, right j = B (rowAt S src own j) r

namespace Linked
variable (z₀ : Linked h B s p r G v d src own A S L left right)
include z₀

omit [Fintype I] in
theorem via (m : i ∈ L \ S) : (own i) ∈ G ∧ i ∈ (own i).via := by
  obtain ⟨X,y,z⟩ := z₀.coverage _ m
  rw [z₀.owner _ y _ (Band.mem z)]
  exact ⟨y,z⟩

theorem used (o : Best A S L P left right) (q : i ∈ P \ S) :
    (own i) ∈ G ∧ i ∈ (own i).via :=
  z₀.via (sdiff_subset_sdiff o.1 Subset.rfl q)

theorem Key (o : Best A S L P left right) (u : i ∈ keySet own G (P \ S)) :
    (own i) ∈ G := by
  rcases mem_union.mp u with q|q
  · exact (z₀.used o q).1
  exact (mem_filter.mp q).2.2.1

theorem repr (_o : Best A S L P left right) (g : X ∈ G) :
    ∃ i ∈ keySet own G (P \ S), own i = X := by
  by_cases m : Disjoint (P \ S) X.via
  · have e := z₀.owner _ g _ X.head
    refine ⟨X.cap,mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩),e⟩
    rw [e]
    exact ⟨rfl,g,m⟩
  obtain ⟨i,q,t⟩ := not_disjoint_iff.mp m
  exact ⟨i,mem_union_left _ q,z₀.owner _ g _ (Band.mem t)⟩

theorem inject (o : Best A S L P left right) (m : i ∈ keySet own G (P \ S))
    (n : k ∈ keySet own G (P \ S)) (q : own i = own k) : i = k := by
  rcases mem_union.mp m with a|a <;> rcases mem_union.mp n with b|b
  · exact o.2.1.unique_row (mem_sdiff.mp a).1 (mem_sdiff.mp b).1
      (z₀.same _ (z₀.used o b).1 _ (q ▸ (z₀.used o a).2) _ (z₀.used o b).2)
  · exact (disjoint_left.mp (mem_filter.mp b).2.2.2 a (q ▸ (z₀.used o a).2)).elim
  · exact (disjoint_left.mp (mem_filter.mp a).2.2.2 b (q.symm ▸ (z₀.used o b).2)).elim
  exact (mem_filter.mp a).2.1.trans ((congrArg Band.cap q).trans (mem_filter.mp b).2.1.symm)

end Linked
end
end FastLDMI.Blocking.Route
