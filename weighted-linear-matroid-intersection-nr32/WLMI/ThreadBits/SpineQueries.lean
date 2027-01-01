import WLMI.ThreadBits.SpineProducts
import WLMI.ThreadBits.RibbonProbe
import WLMI.ThreadBits.PopLaw

/-! # Query costs of the single delayed dictionary on arbitrary candidate data -/
noncomputable section
namespace WLMI.ThreadBits.SpineChecks
open WLMI.History WLMI.Model WLMI.Spine WLMI.Delay WLMI.MM
open WLMI.Twin (tree Value Link)
open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Near (Stored)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r k m h l b : ℕ} {J : Kit K n h} {z : Boxes K n k m}
    {x : V}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

abbrev Mirror (C : Machine K) (J : Kit K n h) :=
  Twin.Records.WLMI.Spine.Kit C.link J J

omit [DecidableEq K] in
theorem storedRow (P : Pairing K n r) (i : Fin n) (j : Fin (span r+k)) :
    Stored z (Spine.row P z i j) := by
  unfold Spine.row Half.join
  cases finSumFinEquiv.symm j with
  | inr a => exact .p i a
  | inl a =>
    dsimp only [Sum.elim]
    unfold basis Half.join
    cases finSumFinEquiv.symm a <;> exact .base _ _

theorem row (L : Laws C) (hz : Joint C.g (Stored z) b)
    (hx : x.snd.fst = Pending.handle C z) (i : Fin n) (hi : x.snd.snd = .nat i.val) (r : ℕ) :
    C.safe b (tree (Spine.rowCode (K:=K) (n:=n) (r:=r) (k:=k) (m:=m)).program) x := by
  apply C.seq
  · apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    erw [C.out_snd]
    have he : x.snd = .prod (Pending.handle C z) (.nat i.val) := by
      cases hw : x.snd <;> rw [hw] at hx hi <;> try cases hi
      rw [← hx]; rfl
    rw [he]
    exact (Pending.Lquery L hz i).check
  · exact C.free rfl

theorem left (L : Laws C) (hm : Mirror C J) (ht : TotalTrees.Plain J.forest)
    (x : AskL J r l) (hz : Joint C.g (Stored x.2.1.1.1.1.1) b) :
    C.safe b (tree (Spine.leftCode J (r:=r) (l:=l)).program)
      ((domainOf (Twin.Proofs.WLMI.Spine.leftCode C.link J J hm)).repr x) := by
  apply L.option
  · apply C.seq
    · apply C.pair (C.free rfl)
      apply C.pair (C.free rfl)
      apply C.seq (C.free rfl)
      apply row L hz _ x.2.2 _ r
      · threadOut C; rfl
      · threadOut C; rfl
    apply ht.pick L l _ (fun j => C.bound hz (storedRow x.2.1.2.2.2.1.1 x.2.2 j))
    threadOut C
    exact C.repr (p:=Spine.rowCode) (Twin.Proofs.WLMI.Spine.rowCode C.link)
      (x.2.1.2.2.2.1.1,x.2.1.1.1.1.1,x.2.2)
  · exact fun _ => C.free rfl
  · exact fun _ _ => C.free rfl

theorem right (hr : Buffers.Plain J.row) (d r l : ℕ) :
    plain (tree (Spine.rightCode J (r:=r) (l:=l) d).program) = true := by
  apply Trees.plain_branch rfl _ rfl
  apply Trees.plain_branch _ rfl rfl
  exact cat (fork rfl (cat rfl hr.peek)) rfl

end WLMI.ThreadBits.SpineChecks
end
