import FastLDMI.Blocking.Route.Trim

/-! A projected physical row solves the true system on the chosen
packets. By optimality, the same row solves the virtual system on
every live surviving position. -/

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



theorem Projected.no_move {j : V}
    (z : Projected B C D (Star.unitVec K j) y) (u : j ∉ s) :
    Supp (s ∩ D) (piece s y) := by
  intro l m
  by_cases a : l ∈ s
  · have e : l ≠ j := fun e => u (e ▸ a)
    have v := z.change l (fun b => m (mem_inter.mpr ⟨a,b⟩))
    simpa [piece,a,e] using v
  exact piece_zero a


namespace Picked
variable (w : Picked h B s p r G v d src own A S L left right P i k)
include w


theorem terminal (l : n ∈ L) (z : Projected B C (pivotMask S P d src p r i k) (Star.unitVec K (rowAt S src own n)) y)
    (u : j ∈ ({p,r} : Finset V)) {t : I → K}
    (q : ∀ a ∈ L, t a = B (rowAt S src own a) j) :
    (readout S P src own d n (y - Star.unitVec K (rowAt S src own n))) ⬝ᵥ t = 0 := by
  have k : Star.unitVec K j ∈ (heads B (pivotMask S P d src p r i k) {p,r} (indexSites own) (P \ S)) :=
    ⟨Sum.inl ⟨j,u⟩,rfl⟩
  have e (m) (b : m ∈ P \ S) : (own m).site.off (B *ᵥ Star.unitVec K j) :=
    w.cut.apart (w.cut.via b) (unit_supp u)
  have f (a) (b : a ∈ L) :
      t a = ports S src own (B *ᵥ Star.unitVec K j) a := by
    rw [q _ b,ports,mulVec,Star.dot_unit]
  rw [supp_dot (w.readout_supp l) f,w.evaluate z.change (w.cut.tail _ k) e,
    add_sub_cancel,Star.alternate w.clean.alt,Star.unit_dot,z.killed j (w.cut.finish u),neg_zero]

theorem transit (l : n ∈ L) (z : Projected B C (pivotMask S P d src p r i k) (Star.unitVec K (rowAt S src own n)) y)
    (u : m ∈ P \ S) (q : n ∉ (own m).via) :
    (readout S P src own d n (y - Star.unitVec K (rowAt S src own n))) ⬝ᵥ realA B S P src own d A m = 0 := by
  have a := w.area u
  have b := w.cut.line u
  have e := w.chosen (w.cut.via u) u
  have t := w.cut.interior u
  unfold Arms.Restore.chosen at b t
  rw [e] at b t
  unfold indexSites at t b
  have f := w.masked a t l z
  rw [realA,if_pos u,f,partialRow,Arms.Restore.contact,neg_dotProduct,
    dotProduct_comm,Star.alternate w.clean.alt,neg_neg]
  have mm : rowAt S src own n ∉ (own m).site.zone := fun h => q ((w.row_in a l).mp h)
  have j := Projected.no_move z mm
  have h : Away (d m) (B *ᵥ echo B (d m) (own m).site.normal) := b.1.2
  rw [sub_dotProduct,zero_dot (j.mono (subset_of_eq e)) h,sub_zero,
    Star.alternate w.clean.alt,zero_dot (b.1.1.mono ((subset_of_eq e.symm).trans
      inter_subset_right)) z.killed,neg_zero]

theorem solve (e : Dual A S P left right Z) (l : Live A Z S L P n) (b : ∀ m ∈ P \ S, n ∉ (own m).via) (z : Projected B C (pivotMask S P d src p r i k) (Star.unitVec K (rowAt S src own n)) y) :
    Z n = (readout S P src own d n (y - Star.unitVec K (rowAt S src own n))) := by
  apply (w.best.raised w.raise).2.1.unique
  · intro a u;rw [e.off _ _ u,readout_off u]
  · intro a u
    have p := (mem_sdiff.mp u).1
    have t : n ≠ a := fun f => l.unused (f.symm ▸ p)
    rw [w.transit l.mem z u (b a u)]
    exact (w.raise.test a u _ (l.support w.best e)
      (fun _ => l.vanish w.best w.upper e p)).mp ((e.via _ _ u).trans (if_neg t))
  · rw [e.left,w.terminal l.mem z (by simp : p ∈ ({p,r} : Finset V)) w.first]
  rw [e.right,w.terminal l.mem z (by simp : r ∈ ({p,r} : Finset V)) w.second]

end Picked
end
end FastLDMI.Blocking.Route
