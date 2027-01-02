import NR15.Tier.IgPacket
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
open Recovery
open Rack Recovery.Book
variable (x : I → Board) (g : I → Grid F) (u : I → Register F)
 (b : Budget T) (m : ∀ i, ((x i).n:ℝ) ≤ T i)
include b m
theorem pay_offset_lit : Paid F (fun i => (g i,x i)) (fun i => ((x i).bloom (g i)).k) T := by
  have z := Fixed.var (F:=F) (X:=Loom F)
  have y := Fixed.var (F:=F) (X:=Loom F × ℕ)
  have l := z.fst.fst.enumerate (y.fst.snd.snd.fst.get y.snd).snd.fst
    (fun i => (x i).bloom (g i)) b
    (fun i => (Nat.cast_le.mpr (x i).listed_shared.le).trans (m i))
  have h := Fixed.var (F:=F) (X:=Loom.Header F)
  exact (pay_loom_lit x b m g).seq
    ((Paid.input.pair l).thenFixed (h.snd.fst.inc h.fst.fst.snd.fst) b)

theorem pay_cover_lit : Paid F (fun i => (g i,x i,u i))
    (fun i => (x i).cover_lit (g i) (u i).2.1 (u i).2.2.1) T := by
  let Y := Grid F × Board × Register F
  have t := Fixed.var (F:=F) (X:=Y)
  have a := Paid.input (F:=F) (a:=fun i => (g i,x i,u i)) (T:=T)
  have k := (a.fst.pair a.snd.fst).seq (pay_offset_lit x g b m)
  have s := (a.snd.fst.pair k).seq (pay_positions_lit x b m _)
  have d := pay_deck (fun i => (g i,x i,u i)) t.snd.fst t.snd.snd.snd.fst Fixed.right b m
  have n := t.snd.fst.fst.fst.fst.pair ((Fixed.num 0).pair (.bit true))
  have w := (Fixed.num (F:=F) (X:=Y) 0).empty
  exact (n.paid _ b).pair (((fixed_blank t.fst).paid _ b).pair
    (((w.pair w).paid _ b).pair (d.pair (s.pair a.snd.snd.snd.snd.fst))))


theorem pay_packet_lit (j : I → ℕ) : Paid F (fun i => (j i,g i,x i,u i))
    (fun i => (x i).packet_lit (g i) (u i) (j i)) T := by
  let Y := (ℕ × Grid F × Board × Register F) × Page F
  have t := Fixed.var (F:=F) (X:=Y)
  have a := t.fst.snd.snd.snd
  have d := a.snd.snd.snd.put t.fst.fst t.snd
  have k := (Fixed.bit (F:=F) (X:=Y) true).pair (t.fst.fst.pair (.num 0))
  exact (Paid.input.pair (Paid.input.snd.seq (pay_cover_lit x g u b m))).thenFixed
    ((a.fst.pair (k.pair d)).pair (Fixed.lit 0).empty) b

end NR53.Packing
