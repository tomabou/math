import FastLDMI.Canopy.Meet
import FastLDMI.Canopy.Move

/-! # Reading exactly one local contact, without recomputing its basis -/
open Matrix
open scoped Matrix
open Sum Finset LDMI
namespace FastLDMI.Harvest
open Numeric Numeric.Entry Unroll Arbor
variable {V K : Type} [DecidableEq V] {k : ℕ}
  {i j x y : V} {a : Fin k} {t : ℕ}
  {P : Input V K} {U : Finset V} {s : Fin k → Event V K}
open Polar
noncomputable section

def gate [Zero K] (s : Fin k → Event V K) (y : Stripe V K) (B : Matrix V V K)
    (n : Fin (k+1)) (i j : V) : K :=
  if y.m i = y.m j then match y.nodes (y.m i) with
    | .pair _ J => J i j
    | _ => 0
  else if h : n.val < k then (s ⟨n,h⟩).low.B i j else B i j

variable [Fintype V] [Field K] (w : Unroll.Path P U s)

def transformed (n : ℕ) := Table.inBasis (w.L n) (-P.mat)

theorem alt_transform (p : Alt P.mat) (n : ℕ) : Alt (transformed w n) :=
  Table.inBasis_alt (alt_neg p) _

theorem ground_read (p : Alt P.mat) (r : (w.x 0).m i = (w.x 0).m j)
    (b : P.mate i ≠ i) (B : Matrix V V K) :
    gate s (w.x 0) B (atTime w i j) i j = transformed w 0 i j ∧
    (transformed w 0 i j ≠ 0 → -(w.x 0).q i ≤ (w.x 0).q j) := by
  classical
  rw [gate,if_pos r]
  have v := w.valid 0
  have u := v.real i
  generalize h : (w.x 0).nodes ((w.x 0).m i) = z at u ⊢
  cases u with
  | point a =>
    have g := (a.singleton _).mp (group_self _ _)
    exact (b ((congrArg _ g).trans (a.fixed.trans g.symm))).elim
  | fork => exact (w.bottom i _ _ _ _ h).elim
  | @pair _ _ _ _ R J a =>
    let C := group (w.x 0) i
    let x : Subtype C := ⟨i,rfl⟩
    let y : Subtype C := ⟨j,r.symm⟩
    have u := (v.block.border ((w.x 0).m i)).sub_basis (Span.subtype C) (v.unit p) (-P.mat)
    have eq : J i j = transformed w 0 i j :=
      congrFun (congrFun ((a.contact (Span.subtype C)).trans u.symm) x) y
    exact ⟨eq,fun h => a.price _ _ rfl r.symm (eq ▸ h)⟩

theorem low_read {x y : Stripe V K} {L M : Matrix V V K} {z : Event V K}
    (f : Step P U x L z y M) (u : IsUnit L.det)
    (l : i ∈ z.scope) (r : j ∈ z.scope) (n : x.m i ≠ x.m j) :
    z.low.B i j = Table.inBasis L (-P.mat) i j ∧
    (z.low.B i j ≠ 0 → -x.q i ≤ x.q j) := by
  classical
  have ll := f.preprice l
  have rr := f.preprice r
  rw [ll,rr]
  rw [f.scope] at l r
  cases f with
  | @branch _ _ h g a b N c o =>
    refine ⟨?_,o.branch.low.price _ _ l r⟩
    change y.m i = h at l
    change y.m j = h at r
    let C := fun k => y.m k = h
    let i' : Subtype C := ⟨i,l⟩
    let j' : Subtype C := ⟨j,r⟩
    have m : b.m i ≠ b.m j := by simpa [opening,l,r] using n
    have t : (restore y h M N).submatrix (Subtype.val : Subtype C → V) Subtype.val =
        N.submatrix (Subtype.val : Subtype C → V) (Subtype.val : Subtype C → V) :=
      Matrix.ext fun i j => if_pos ⟨i.property,j.property⟩
    have e := o.localBlock.sub_basis (Span.subtype C) u (-P.mat)
    rw [t] at e
    have v := congrFun (congrFun (o.branch.low.contact (Span.subtype C)) i') j'
    refine v.trans ?_
    rw [exterior,of_apply,if_neg (show (b.m ∘ Subtype.val) i' ≠ (b.m ∘ Subtype.val) j' from m)]
    exact congrFun (congrFun e.symm i') j'

end
end FastLDMI.Harvest
