import NR15.Tier.BoardCost

/-! Materialization of child tables and reconstruction of parent columns. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream
open NR53
variable {I : Type*} {T : I → ℝ} {D : I → ℕ} {F : Type} [Field F] [DecidableEq F]
  {x : I → Board F}

abbrev HalfArg := (ℕ × ℕ) × Index × Grid Bool × Mem Bool

abbrev RestoreArg (F : Type) :=
  (ℕ × ℕ) × (Mem Bool × Mem Bool × Index) × Grid F × Grid F

namespace Fit
variable (r : Fit x D T)
include r

theorem slice {l k : I → ℕ}
    (offset : Paid F (fun i => (x i).raw) (fun i => (l i,k i)) T)
    (h : ∀ i, k i ≤ D i) :
    Paid F (fun i => (x i).raw) (fun i => ((x i).slice (l i) (k i)).raw) T := by
  let a := fun i => (x i).raw
  let p := Paid.input (F := F) (a := a) (T := T)
  have mat : Paid F a (fun i => Board.subTable (x i).next (x i).shrunk) T := by
    apply (r.index.pair r.shrink).seq
    exact Fixed.payRect Fixed.left.fst Fixed.left.fst
      (show Fixed F (fun z : ((Index × Grid F) × ℕ) × ℕ =>
        z.1.1.2 (z.1.1.1.2.1 z.1.2) (z.1.1.1.2.1 z.2)) by circuit)
      _ r.budget (fun i => r.grid _ (r.next i) (r.next i))
  have u : Paid F a (fun i => Board.subUsage (l i) (k i) (x i).used) T := by
    apply (offset.pair p.snd.snd.fst).seq
    exact Fixed.payTab Fixed.left.snd (.bit false)
      (show Fixed F (fun z : ((ℕ × ℕ) × Mem Bool) × ℕ =>
        z.1.2 (z.1.1.1+z.2)) by circuit) _ r.budget (fun i => r.line _ (h i))
  have g : Paid F a (fun i => Board.subMask (l i) (k i)
      (x i).next (x i).label (x i).selection) T := by
    apply (offset.pair (r.index.pair (p.snd.snd.snd.pair r.selection))).seq
    exact Fixed.grid Fixed.left.snd Fixed.right.fst.fst (.bit false)
      (show Fixed F (fun z : (HalfArg × ℕ) × ℕ =>
        z.1.1.2.2.1 (z.1.1.1.1+z.1.2) (z.1.1.2.1.2.1 z.2) &&
          !z.1.1.2.2.2 (z.1.1.2.1.2.1 z.2)) by circuit)
      _ r.budget (fun i => r.grid _ (h i) (r.next i))
  exact (r.index.fst.pair offset.snd).pair (mat.pair (u.pair g))

theorem left :
    Paid F (fun i => (x i).raw) (fun i => ((x i).slice 0 ((x i).t / 2)).raw) T := by
  apply r.slice _ (fun i => by have := r.times i; omega)
  exact (show Fixed F (fun z : Raw F => ((0:ℕ),z.1.2/2)) by circuit).paid _ r.budget

theorem right :
    Paid F (fun i => (x i).raw)
      (fun i => ((x i).slice ((x i).t/2) ((x i).t/2)).raw) T := by
  apply r.slice _ (fun i => by have := r.times i; omega)
  exact (show Fixed F (fun z : Raw F => (z.1.2/2,z.1.2/2)) by circuit).paid _ r.budget

theorem single :
    Paid F (fun i => (x i).raw) (fun i => (x i).single) T := by
  let a := fun i => (x i).raw
  let p := Paid.input (F := F) (a := a) (T := T)
  have g : Paid F a (fun i => oneGrid F (x i).n (x i).label (x i).selection) T := by
    apply (p.fst.fst.pair (p.snd.snd.snd.pair r.selection)).seq
    exact Fixed.payRect Fixed.left (.num 1)
      (show Fixed F (fun z : ((ℕ × Grid Bool × Mem Bool) × ℕ) × ℕ =>
        if z.1.1.2.1 0 z.1.2 && !z.1.1.2.2 z.1.2 then (1:F) else 0) by circuit)
      _ r.budget (fun i => r.grid _ (r.cols i) (r.pos i))
  exact ((p.fst.fst.pair ((Fixed.num 1).paid _ r.budget)).pair (r.lift.pair g)).seq
    (r.product (fun i => (x i).n) (fun _ => 1) _ _ (fun i => (r.valid i).pos)
      (fun i => by have := r.size i; omega))

theorem join (Y Z : I → Grid F) :
    Paid F (fun i => (((x i).raw,Y i),Z i)) (fun i => (x i).join (Y i) (Z i)) T := by
  let a := fun i => (((x i).raw,Y i),Z i)
  let p := Paid.input (F := F) (a := a) (T := T)
  let q := p.fst.fst
  let v := q.seq ((r.some true).pair (r.selection.pair r.index))
  have g : Paid F a (fun i => restoreGrid (x i).n (x i).t (x i).present
      (x i).selection (x i).next (Y i) (Z i)) T := by
    apply (q.fst.pair (v.pair (p.fst.snd.pair p.snd))).seq
    exact Fixed.payRect Fixed.left.fst Fixed.left.snd
      (show Fixed F (fun z : (RestoreArg F × ℕ) × ℕ =>
        if decide (z.1.2 = 0) || (z.1.1.2.1.1 z.1.2 && !z.1.1.2.1.2.1 z.1.2) then
          if z.2 < z.1.1.1.2 / 2 then z.1.1.2.2.1 (z.1.1.2.1.2.2.2.2 z.1.2) z.2
          else z.1.1.2.2.2 (z.1.1.2.1.2.2.2.2 z.1.2) (z.2 - z.1.1.1.2 / 2)
        else 0) by circuit)
      _ r.budget (fun i => r.grid _ (r.cols i) (r.times i).le)
  exact (q.fst.pair ((q.seq r.lift).pair g)).seq
    (r.product (fun i => (x i).n) (fun i => (x i).t) _ _ (fun i => (r.valid i).pos)
      (fun i => by have := r.size i; omega))

end Fit
end NR15.Tier.Stream
