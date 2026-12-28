import GMP.Refresh.Wave

/-!
# Supports in the current tree

The certificate records one or two actual distinct tree positions.
It is used to reason about the geometry. Query code uses the stored
numeric names directly.
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Names GMP.Refresh
open GMP.Search.Ordered.Input
open GMP.Panels (FrozenChart)
open UMP.HI Finset Matrix

variable {n m k i j : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {u v : Node n m}
    {rank rank' rot rot' : ℕ → ℕ} {C E : SignalSpace n m}

variable (B : h.Bag) {B' : h.Bag}

open GMP.Panels (atom)
variable {x y : B.Sprig} {w : Four.Support B.Sprig}

def realizes : Four.Support B.Sprig → SignalSpace n m
  | .one x => atom x.val
  | .pair x y => atom x.val + atom y.val

structure Rep (C : SignalSpace n m) where
  support : Four.Support B.Sprig
  valid : support.Valid
  value : C = B.realizes support

theorem branch_signal (r : Tour.Realizes G B.activeAt rot rank) (x : B.Sprig) :
    (B.grove r).side x = voice rank (atom x.val) := by
  funext i
  rw [B.grove_side,voice,Refresh.wave]
  simp [atom]

namespace Rep

variable {B : h.Bag} (rep : B.Rep C) {x y : B.Sprig}

theorem member (x : B.Sprig) :
    x ∈ rep.support ↔ C x.val ≠ 0 := by
  obtain ⟨w,ok,rfl⟩ := rep
  cases w with
  | one u =>
    change x = u ↔ atom u.val x.val ≠ 0
    simp [atom, Subtype.ext_iff,eq_comm]
  | pair u v =>
    change x = u ∨ x = v ↔ (atom u.val x.val + atom v.val x.val) ≠ 0
    have d : u.val ≠ v.val := fun eq => ok (Subtype.ext eq)
    by_cases e : x.val = u.val
    · simp [atom,e,Subtype.ext_iff,d.symm]
    simp [atom,e,Subtype.ext_iff,Ne.symm e]
    exact eq_comm

include rep in
theorem on_tree (u : Node n m) (nz : C u ≠ 0) : B.basisFlag u = true := by
  obtain ⟨w,_,rfl⟩ := rep
  cases w with
  | one x =>
    by_cases e : x.val = u
    · exact e ▸ x.property
    simp [realizes,atom,e] at nz
  | pair x y =>
    by_cases e : x.val = u
    · exact e ▸ x.property
    by_cases g : y.val = u
    · exact g ▸ y.property
    simp [realizes,atom,e,g] at nz

theorem bit (r : Tour.Realizes G B.activeAt rot rank) :
    rep.support.bit (B.grove r) = voice rank C := by
  obtain ⟨w,_,rfl⟩ := rep
  cases w with
  | one x => exact B.branch_signal r x
  | pair x y =>
    change (fun p => (B.grove r).side x p ^^ (B.grove r).side y p) =
      voice rank (atom x.val + atom y.val)
    rw [voice_add,← B.branch_signal r,← B.branch_signal r]
    rfl

theorem duo (d : rep.support.Duo x y) : C = atom x.val + atom y.val := by
  rw [rep.value]
  rcases d.orient with e|e
  · rw [e]; rfl
  rw [e,realizes,add_comm]

end Rep
end GMP.Panels.FrozenChart.Bag

