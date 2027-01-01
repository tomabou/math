import FastLDMI.Blocking.Route.Inputs

/-! Proof of the restart criterion.  Only the surveys of consumed
bands have to be performed anew. -/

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


theorem mute (g : X ∈ G) (a : ∀ c ∈ X.via, x ⬝ᵥ v c = 0) :
    X.site.off x := by
  obtain ⟨_,F,pos,m,p⟩ := w.flag _ g
  apply (p.iff _).mp
  intro i
  rw [←m.vec]
  exact a _ ((m.exact _).mpr ⟨_,rfl⟩)

theorem dead (q : Projection B C (pivotMask S P d src p r i k) (heads B (pivotMask S P d src p r i k) {p,r} (indexSites own) (P \ S))) (e : Dual A S P left right Z)
    (t : m ∈ keySet own G (P \ S)) (a : m ∉ P \ S)
    (u : m ∉ (openKeys A Z S L P own G))
    (j : l ∈ (Arms.Restore.rows (indexSites own) (openKeys A Z S L P own G) ((S \ P).image src))) :
    (indexSites own m).off (C l) := by
  classical
  obtain ⟨n,y,r,b,rfl,z⟩ := w.physical q j
  have l (i) (m' : i ∈ (own m).via) : ¬Live A Z S L P i :=
    fun v => u (mem_filter.mpr ⟨mem_sdiff.mpr ⟨t,a⟩,_,m',v⟩)
  apply w.mute (w.key t)
  intro c d
  rw [←w.new_entry q e r b z t a (fun v => l n v r) d]
  have m := mem_sdiff.mp (w.members _ (w.key t) d)
  exact by_contra fun h => l _ d (r.step m.1 m.2 (w.idle t a d) h)

theorem strict (q : Projection B C (pivotMask S P d src p r i k) (heads B (pivotMask S P d src p r i k) {p,r} (indexSites own) (P \ S))) (e : Dual A S P left right Z)
    (u : m ∈ P \ S)
    (j : l ∈ (Arms.Restore.rows (indexSites own) (openKeys A Z S L P own G) ((S \ P).image src))) :
    Blocked h B (pivotMask S P d src p r i k) (indexSites own m)
      (selected (pivotMask S P d src p r i k) (indexSites own m))
      (Arms.Restore.restore C (pivotMask S P d src p r i k) l) := by
  obtain ⟨n,y,r,b,rfl,z⟩ := w.physical q j
  exact w.blocked q e r b z u

variable {res : I → Finset V}

theorem restart (o : Alt C) (g : Pivot B (pivotMask S P d src p r i k) C)
    (e : Dual A S P left right Z)
    (load₀ : ∀ m ∈ P \ S, Surveyed h C (pivotMask S P d src p r i k) (indexSites own m)
      (wire B (indexSites own m) (d m)) (res m)) :
    Restart h B C s (pivotMask S P d src p r i k) {src i,src k} {p,r}
      (indexSites own) (keySet own G (P \ S)) (P \ S)
      (openKeys A Z S L P own G) ((S \ P).image src) res where
  cut := w.cut
  project := w.project o g
  clean := w.clean_after o g
  terminals := by
    apply disjoint_left.mpr
    intro j t
    obtain ⟨n,a,rfl⟩ := mem_image.mp t
    exact fun k => w.outside _ (mem_sdiff.mp a).1 (mem_sdiff.mp k).1
  live _ a := mem_sdiff.mpr ⟨(openings a).1,(openings a).2.1⟩
  unused _ t a := (w.cut.active _ t).congr (w.stable o g t a)
  dead _ t u a _ j := w.dead (w.project o g) e t a u j
  strict _ u _ j := w.strict (w.project o g) e u j
  loaded m a := by rw [w.chosen (w.cut.via a) a];exact load₀ m a

theorem retain (o : Alt C) (g : Pivot B (pivotMask S P d src p r i k) C)
    (e : Dual A S P left right Z)
    (load₀ : ∀ m ∈ P \ S, Surveyed h C (pivotMask S P d src p r i k) (indexSites own m)
      (wire B (indexSites own m) (d m)) (res m)) :
    Restarted h C s (pivotMask S P d src p r i k) (indexSites own) (P \ S)
      (openKeys A Z S L P own G) ((S \ P).image src) res :=
  (w.restart o g e load₀).result

end Picked
end
end FastLDMI.Blocking.Route
