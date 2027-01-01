import FastLDMI.Blocking.Route.Solve

/-! Consequences for a single physical pivot.  On every surviving
live row the used site has no strictly larger packet, while the next
test on an untouched site is exactly the residual DAG entry. -/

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


theorem physical_silent (u : X ∈ G) (j : c ∈ X.via)
    (e : Dual A S P left right Z) (l : Live A Z S L P n)
    (b : ∀ m ∈ P \ S, n ∉ (own m).via) (z : Projected B C (pivotMask S P d src p r i k) (Star.unitVec K (rowAt S src own n)) y) :
    Z n ⬝ᵥ A c = partialRow B X.site y ⬝ᵥ v c := by
  rw [supp_dot (l.support w.best e) (w.entry _ u _ j),
    w.solve e l b z,w.masked u ((w.ready _ u).inside _ j) l.mem z]

theorem blocked (q : Projection B C (pivotMask S P d src p r i k) (heads B (pivotMask S P d src p r i k) {p,r} (indexSites own) (P \ S)))
    (e : Dual A S P left right Z) (l : Live A Z S L P n)
    (b : ∀ m ∈ P \ S, n ∉ (own m).via) (z : Projected B C (pivotMask S P d src p r i k) (Star.unitVec K (rowAt S src own n)) y)
    (u : m ∈ P \ S) :
    Blocked h B (pivotMask S P d src p r i k) (indexSites own m)
      (selected (pivotMask S P d src p r i k) (indexSites own m))
      (Arms.Restore.restore C (pivotMask S P d src p r i k) (rowAt S src own n)) := by
  obtain ⟨_,F,pos,a,c⟩ := w.flag _ (w.area u)
  obtain ⟨j,t⟩ := (a.exact _).mp (w.position u)
  have x : rowAt S src own n ∉ (own m).site.zone :=
    fun p => b _ u ((w.row_in (w.area u) l.mem).mp p)
  refine (w.cut.stage (w.cut.via u)).blocked q z x c (i:=j) ?_ ?_
  · rw [w.chosen (w.cut.via u) u,←a.sel,t]
  intro f r
  have d := (a.exact _).mpr ⟨f,rfl⟩
  rw [indexSites,←a.vec,←w.physical_silent (w.area u) d e l b z]
  exact l.vanish w.best w.upper e (mem_sdiff.mp u).1
    ⟨w.members _ (w.area u) d,t ▸ a.order r,w.same _ (w.area u) _ (w.position u) _ d⟩

theorem stable (o : Alt C) (g : Pivot B (pivotMask S P d src p r i k) C) (t : m ∈ keySet own G (P \ S)) (a : m ∉ P \ S) :
    Agree B C (own m).site.zone := by
  have p := w.cut.old t a
  apply unchanged p (w.project o g)
  apply (w.clean_after o g).restrict _ p.active.whole
  exact p.untouched.trans (sdiff_subset_sdiff (w.cut.sub _ t) Subset.rfl)

theorem idle (t : m ∈ keySet own G (P \ S)) (a : m ∉ P \ S) (u : c ∈ (own m).via) : c ∉ P := by
  intro p
  have j := w.members _ (w.key t) u
  have k := mem_sdiff.mpr ⟨p,(mem_sdiff.mp j).2⟩
  exact a ((w.inject w.best (mem_union_left _ k) t
    (w.owner _ (w.key t) _ (Band.mem u))) ▸ k)

theorem new_entry (q : Projection B C (pivotMask S P d src p r i k) (heads B (pivotMask S P d src p r i k) {p,r} (indexSites own) (P \ S)))
    (e : Dual A S P left right Z) (l : Live A Z S L P n)
    (b : ∀ m ∈ P \ S, n ∉ (own m).via) (z : Projected B C (pivotMask S P d src p r i k) (Star.unitVec K (rowAt S src own n)) y)
    (t : m ∈ keySet own G (P \ S)) (a : m ∉ P \ S)
    (x : n ∉ (own m).via) (u : c ∈ (own m).via) :
    Z n ⬝ᵥ A c = C (rowAt S src own n) ⬝ᵥ v c := by
  have j := w.key t
  have k := Projected.no_move z (fun p => x ((w.row_in j l.mem).mp p))
  have v₀ := w.cut.vanished t a
  unfold selected indexSites at v₀
  rw [v₀] at k
  have r : piece (own m).site.zone y = 0 := funext fun i => k _ (notMem_empty i)
  rw [w.physical_silent j u e l b z,partialRow,r,sub_zero,contact_restore q z,
    dotProduct_comm,dotProduct_comm (C _)]
  apply support_dot ((w.ready _ j).inside _ u).1
  exact fun _ l => restore_off (mem_sdiff.mp ((w.cut.old t a).untouched l)).2

end Picked
end
end FastLDMI.Blocking.Route
