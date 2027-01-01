import FastLDMI.Blocking.Route.Retain

/-! Untouched sites preserve their interiors and the old order
remains a topological order on the surviving bands. -/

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



def remain (A Z : I → I → K) (S L P : Finset I)
    (own : I → Band I V K) (G : List (Band I V K)) :=
  G.filter fun X => X.cap ∈ openKeys A Z S L P own G

omit [Fintype V] [DecidableEq V] in
theorem remain_iff :
    X ∈ (remain A Z S L P own G) ↔ X ∈ G ∧ X.cap ∈ (openKeys A Z S L P own G) := by
  simp [remain]

omit [Fintype V] [DecidableEq V] in
theorem cap_open (t : m ∈ (openKeys A Z S L P own G)) :
    (own m).cap = m := by
  classical
  have j := openings t
  exact (mem_filter.mp ((mem_union.mp j.1).resolve_left j.2.1)).2.1.symm

namespace Picked
variable (w : Picked h B s p r G v d src own A S L left right P i k)
include w


theorem open_iff :
    X ∈ (remain A Z S L P own G) ↔ ∃ i ∈ (openKeys A Z S L P own G), own i = X := by
  rw [remain_iff]
  constructor
  · rintro ⟨a,b⟩;exact ⟨X.cap,b,w.owner _ a _ X.head⟩
  rintro ⟨i,t,rfl⟩
  exact ⟨w.key (openings t).1,by rwa [cap_open t]⟩

theorem active (o : Alt C) (g : Pivot B (pivotMask S P d src p r i k) C) (t : m ∈ (openKeys A Z S L P own G)) :
    (own m).site.Active h C :=
  (w.cut.active _ (openings t).1).congr (w.stable o g (openings t).1 (openings t).2.1)

theorem same_contact (o : Alt C) (g : Pivot B (pivotMask S P d src p r i k) C)
    (t : m ∈ (openKeys A Z S L P own G)) (u : n ∈ (openKeys A Z S L P own G))
    (a : m ≠ n) :
    (own m).site.orth (own n).site C := by
  obtain ⟨t,b,_⟩ := openings t
  have r := openings u
  intro x e
  apply (w.active o g u).off_of
  intro y d
  rw [dotProduct_comm]
  exact (w.cut.old r.1 r.2.1).orth (w.cut.old t b) (w.project o g)
    (w.cut.orth _ t _ r.1 a) ((w.cut.old r.1 r.2.1).unused d)
    ((w.cut.old t b).unused e)

theorem residual_entry (o : Alt C) (g : Pivot B (pivotMask S P d src p r i k) C)
    (e : Dual A S P left right Z)
    (t : m ∈ (openKeys A Z S L P own G)) (u : c ∈ (openKeys A Z S L P own G))
    (a : m ≠ c) (l : Live A Z S L P n) (j : n ∈ (own c).via)
    {f : I} (d : f ∈ (own m).via) :
    Z n ⬝ᵥ A f = C (own c).site.pivot ⬝ᵥ v f := by
  have q := w.project o g
  have r := openings t
  have v := openings u
  have b : ∀ m ∈ P \ S, n ∉ (own m).via :=
    fun _ x z => v.2.1 ((w.separate_via (w.cut.via x) v.1 z j) ▸ x)
  have y := (mem_sdiff.mp
    ((w.cut.old v.1 v.2.1).untouched (w.member (w.key v.1)).1.mem)).2
  have h := w.via_row (w.key v.1) j
  obtain ⟨y,z⟩ := q.project (Star.unitVec K (rowAt S src own n)) (fun l p => by
    have e : l ≠ rowAt S src own n := fun e => y (h ▸ e ▸ p)
    simp [e])
  rw [←h]
  exact w.new_entry q e l b z r.1 r.2.1 (fun x => a (w.separate_via r.1 v.1 x j)) d

theorem preserve_order (o : Alt C) (g : Pivot B (pivotMask S P d src p r i k) C)
    (e : Dual A S P left right Z)
    (t : m ∈ (openKeys A Z S L P own G)) (u : c ∈ (openKeys A Z S L P own G))
    (a : Before (own m) (own c)) :
    Cross C (own m).site.zone (own c).site.zone (own m).site.normal
      (C (own m).site.pivot) := by
  have j : m ≠ c := by
    rintro rfl
    exact (a _ (own m).head _ (own m).head).false
  have s := openings t
  obtain ⟨_,_,n,b,l⟩ := openings u
  have x : (own m).site.off (C (own c).site.pivot) := by
    apply w.mute (w.key s.1)
    intro f d
    rw [←w.residual_entry o g e t u j l b d]
    exact by_contra fun p => (a.via d b).asymm (l.forward w.best e w.upper p)
  apply (w.active o g t).cut o (w.cut.disjoint _ s.1 _ (openings u).1 j)
  intro i p y z
  exact (w.same_contact o g t u j).missed (fun k => k x) z p

end Picked
end
end FastLDMI.Blocking.Route
