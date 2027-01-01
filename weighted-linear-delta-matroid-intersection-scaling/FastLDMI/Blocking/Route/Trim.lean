import FastLDMI.Blocking.Route.Read

/-! Physical interpretation of the masked contact with each band. -/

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



def trim (X : Arms.Site V K) (y : V → K) := y - piece X.zone y

omit [Fintype V] in
theorem trim_in {X : Arms.Site V K} (a : j ∈ X.zone) : trim X y j = 0 := by
  rw [trim,Pi.sub_apply,piece_id a,sub_self]

omit [Fintype V] in
theorem trim_out {X : Arms.Site V K} (a : j ∉ X.zone) : trim X y j = y j := by
  rw [trim,Pi.sub_apply,piece_zero a,sub_zero]

theorem trim_dot {X : Arms.Site V K} :
    y ⬝ᵥ trim X x = trim X y ⬝ᵥ x := by
  rw [trim,trim,dotProduct_sub,sub_dotProduct,piece_swap]

namespace Picked
variable (w : Picked h B s p r G v d src own A S L left right P i k)
include w


theorem row_in (g : X ∈ G) (l : n ∈ L) :
    rowAt S src own n ∈ X.site.zone ↔ n ∈ X.via := by
  unfold rowAt
  by_cases a : n ∈ S
  · rw [if_pos a]
    exact iff_of_false (fun e => w.outside _ a ((w.member g).2.1 e))
      (fun e => (mem_sdiff.mp (w.members _ g e)).2 a)
  rw [if_neg a]
  obtain ⟨m,e⟩ := w.via (mem_sdiff.mpr ⟨l,a⟩)
  have y := (w.member m).1.mem
  constructor
  · intro p
    have t : own n = X := by_contra fun t => disjoint_left.mp (w.apart m g t) y p
    rwa [←t]
  intro b
  rwa [←w.owner _ g _ (Band.mem b)]

theorem correspondence (g : X ∈ G) (l : n ∈ L) :
    link B S src own X x n =
      ports S src own (trim X.site (B *ᵥ x)) n := by
  simp only [link,ports]
  split
  · exact (trim_in ((w.row_in g l).mpr ‹_›)).symm
  exact (trim_out (y:=B *ᵥ x) (fun a => ‹n ∉ X.via› ((w.row_in g l).mp a))).symm

theorem trim_off (g : X ∈ G) (a : X.site.inside x) (m : n ∈ P \ S) :
    (own n).site.off (trim X.site (B *ᵥ x)) := by
  by_cases e : X = own n
  · rw [←e]
    intro j u
    rw [trim_in u,trim_in (w.member g).1.mem,zero_mul]
  have d := disjoint_right.mp (w.apart g (w.area m) e)
  intro j u
  rw [trim_out (d u),trim_out (d (w.member (w.area m)).1.mem)]
  exact w.orth g (w.area m) e x a _ u

theorem trim_tail (g : X ∈ G) (a : X.site.inside x) :
    Away {p,r} (trim X.site (B *ᵥ x)) := by
  intro j u
  rw [trim_out (disjoint_right.mp (w.member g).2.2 u)]
  exact (retreat (closure w.chain g) w.clean.alt u).silent a

theorem masked (g : X ∈ G) (a : X.site.inside x)
    (l : n ∈ L) (z : Projected B C (pivotMask S P d src p r i k) (Star.unitVec K (rowAt S src own n)) y) :
    (readout S P src own d n (y - Star.unitVec K (rowAt S src own n))) ⬝ᵥ link B S src own X x =
      partialRow B X.site y ⬝ᵥ x := by
  rw [supp_dot (w.readout_supp l) (fun _ => w.correspondence g),
    w.evaluate z.change (w.trim_tail g a) (fun _ => w.trim_off g a),add_sub_cancel,
    trim_dot,Star.alternate w.clean.alt,partialRow,Arms.Restore.contact,neg_dotProduct,dotProduct_comm x]
  rfl

end Picked
end
end FastLDMI.Blocking.Route
