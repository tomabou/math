import Rank2.Local.Square

/-! Generators of the original kernel from a test matrix at a regular
trial point. Even for rank zero, the same code and postcondition apply. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m
open Elim Code Internal
namespace Square
variable {h t r G N : ℕ} {g : Gauge K} [DecidableEq K]
    {Y Z : Mid m K} {H L : ℕ[X]}

variable {a : Kit m}
abbrev Data (m : ℕ) := Both (Base m) (Full m)

def back (a : Kit m) : Code (Data m) (Full m) :=
  let H := Code.call Cost.plusM (Merge.ident T _)
    (.call a.mul (.seq .fst (shift a)) (.seq .fst .fst))
  .call a.mul H .snd

def backH (m G h : ℕ) := high m G (2+high m G (shiftH m G h) h+3) h

theorem Good.back (ha : Good a w G) (hb : Small g h B) (hx : Stage.Bounded g h x)
    (hr : regular B (scales x)) (hy : Small g h Y) :
    Cost g (Square.back a) ((B,x),Y) (((1:Mid m K)+res B (scales x)*B)*Y : Mid m K) (11*w) (backH m G h) := by
  have ht := size_line m
  have hi := Merge.identity (I:=T) (A:=Data m) g ((B,x),Y)
  have hc := Cost.fst (g:=g) (h:=h) (B:=Base m) (D:=Full m) (y:=(B,x)) ⟨hb,hx⟩ Y
  have hu := Cost.snd (g:=g) (h:=h) (A:=Base m) (B:=Full m) (y:=Y) (B,x) hy
  have hs := (hc.seq (ha.shift hb hx hr)).weaken (show 0+7*w ≤ 7*w by omega)
    (show max h (shiftH m G h) ≤ shiftH m G h by unfold shiftH high prodH; omega)
  have hv := (hi.matAdd (hs.matMul hc.left ha.mul ht ht ht)).matMul hu ha.mul ht ht ht
  refine hv.weaken ?_ le_rfl
  unfold Cost.plusW
  have := ha.area ht ht (le_refl 9)
  have := ha.area ht ht (by decide : 1 ≤ 9)
  omega

def generate (a : Kit m) : Code (Data m) (Full m) :=
  let M := back a
  .call minusM (Merge.ident T _) (.call a.mul M (.seq (.seq M a.elim) .snd))

def genH (m G h : ℕ) := 2 + high m G (backH m G h) (pivotH m G (backH m G h)) + 3

theorem Good.generate (ha : Good a w G) (hb : Small g h B) (hx : Stage.Bounded g h x)
    (hr : Resolves B (scales x) Z) (hy : Small g h Y)
    (ht : TestMatrix (Transfer.advance B Z) (moveR B Z D) Y) :
    ∃ O : Mid m K, Cost g (Square.generate a) ((B,x),Y) O (26*w) (genH m G h) ∧
      Presents (Quiet B D) O := by
  have hl := size_line m
  have hm := ha.back hb hx hr.regular hy
  rw [hr.res_eq] at hm
  obtain ⟨i,P,hp,_,hv⟩ := solve_expr hm.expr ha.elim hl
  have hu : Cost g (((Square.back a).seq a.elim).seq .snd) ((B,x),Y) P (11*w+w)
      (pivotH m G (backH m G h)) := ⟨hv.1,hv.2⟩
  have hi := Merge.identity (I:=T) (A:=Data m) g ((B,x),Y)
  have hc := hi.matSub (hm.matMul hu ha.mul hl hl hl)
  refine ⟨_,hc.weaken ?_ le_rfl,from_kernel (test_return hr ht) hp⟩
  unfold Cost.plusW
  have := ha.area hl hl (le_refl 9)
  have := ha.area hl hl (by decide : 1 ≤ 9)
  omega

end Square
end Rank2.Local
