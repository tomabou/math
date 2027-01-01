import FastLDMI.Blocking.Route.Real

/-! Reading a correction as one coefficient per transit and one
per terminal. This suffices to evaluate every physical column
that vanishes on the last pair and is off on each used site. -/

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



def readout (S P : Finset I) (src : I → V) (own : I → Band I V K) (d : I → Finset V)
    (n : I) (x : V → K) :=
  Star.unitVec K n + piece (P ∩ S) (fun j => x (src j)) +
    piece (P \ S) (fun j => (own j).site.normal ⬝ᵥ piece (d j) x)

omit [Fintype I] in
theorem readout_off (u : m ∉ P) :
    readout S P src own d n x m = if n = m then 1 else 0 := by
  simp [readout,piece,u,eq_comm,Star.unitVec,Pi.single_apply]

theorem piece_dot : piece D x ⬝ᵥ y = ∑ i ∈ D, x i * y i := by
  unfold dotProduct
  rw [←sum_subset (subset_univ D) (f:=fun i => piece D x i * y i)
    (fun i _ n => by simp [piece,n])]
  exact sum_congr rfl fun i m => by rw [piece_id m]

def ports (S : Finset I) (src : I → V) (own : I → Band I V K) (x : V → K) :=
  fun j => x (rowAt S src own j)

namespace Picked
variable (w : Picked h B s p r G v d src own A S L left right P i k)
include w


theorem readout_supp (l : n ∈ L) :
    Supp L (readout S P src own d n x) := by
  intro j t
  rw [readout_off (fun a => t (w.best.1 a)),if_neg (show n ≠ j from fun q => t (q ▸ l))]

theorem pair_sum :
    piece {src i,src k} x ⬝ᵥ y =
      ∑ j ∈ P ∩ S, x (src j) * ports S src own y j := by
  rw [piece_dot,w.terms,sum_pair w.different.symm,sum_pair w.two]
  simp [ports,rowAt,w.source₁,w.source₂]

theorem packet_sum (m : ∀ j ∈ P \ S, (own j).site.off y) :
    (∑ n ∈ P \ S,
      piece (selected (pivotMask S P d src p r i k) (indexSites own n)) x) ⬝ᵥ y =
    ∑ j ∈ P \ S, ((own j).site.normal ⬝ᵥ piece (d j) x) * ports S src own y j := by
  rw [sum_dotProduct]
  refine sum_congr rfl fun j e => ?_
  rw [w.chosen (mem_union_left _ e) e]
  have v := Site.off.dot (X:=indexSites own) (i:=j) (m _ e)
    ((piece_supp _ x).mono (w.held e).sub)
  rw [v,mul_comm]
  simp [ports,rowAt,(mem_sdiff.mp e).2,indexSites]

theorem parts (a : Supp (pivotMask S P d src p r i k) x) :
    piece {src i,src k} x + (piece {p,r} x + ∑ n ∈ P \ S,
      piece (selected (pivotMask S P d src p r i k) (indexSites own n)) x) = x := by
  let z := x - piece {src i,src k} x
  have j := w.cut.parts (supp_sub a ((piece_supp _ x).mono w.cut.start))
    (fun l e => by simp [piece,e])
  have e (T : Finset V) (t : T ⊆ s) : piece T z = piece T x := by
    ext a
    by_cases m : a ∈ T
    · simp [piece,z,m,disjoint_left.mp w.singles (t m)]
    simp [piece,m]
  change piece _ z + ∑ i ∈ _, piece _ z = _ at j
  rw [e _ w.last.sub,sum_congr rfl (fun i m => e
    (selected _ (indexSites own i)) (inter_subset_left.trans (w.member (w.area m)).2.1))] at j
  rw [j,add_sub_cancel]

theorem evaluate (a : Supp (pivotMask S P d src p r i k) x)
    (u : Away {p,r} y) (m : ∀ j ∈ P \ S, (own j).site.off y) :
    readout S P src own d n x ⬝ᵥ ports S src own y =
      (Star.unitVec K (rowAt S src own n) + x) ⬝ᵥ y := by
  have e := congrArg (fun z => z ⬝ᵥ y) (w.parts a)
  dsimp only at e
  rw [add_dotProduct,w.pair_sum,add_dotProduct,zero_dot (piece_supp _ _) u,
    zero_add,w.packet_sum m] at e
  rw [readout,add_dotProduct,add_dotProduct,piece_dot,piece_dot,add_assoc,
    e,Star.unit_dot,add_dotProduct,Star.unit_dot]
  rfl

end Picked
end
end FastLDMI.Blocking.Route
