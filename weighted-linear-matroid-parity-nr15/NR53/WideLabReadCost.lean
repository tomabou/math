import NR53.WideLabCursor
import NR53.ArchiveScalarCost

/-! Offset clocks are used only through their length and single-index loads. All arithmetic, addressing and array accesses are charged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive.Wide
open Finset Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
variable {i j k l n t σ : ℕ} {G G₀ Z : Mem (Pile F)}
variable {S : X → Survey F} {B : X → Block F} {D : X → Directory F}
  {P : X → Path F} {H : X → Pile F} {W : X → Foot F} {L K J : X → ℕ}
  {C : X → Cursor F} {M : X → ℕ × ℕ} {E : X → Event F} {Z₀ : X → Mem (Pile F)}

theorem fixed_count (s : Fixed F S) (b : Fixed F B) :
    Fixed F (fun x => (segment (S x) (B x)).1) :=
  (s.fst.snd.get b.fst.snd).fst.dec b.snd.fst.snd

theorem fixed_record (s : Fixed F S) (b : Fixed F B) (k : Fixed F K) :
    Fixed F (fun x => (segment (S x) (B x)).2 (K x)) :=
  (s.fst.snd.get b.fst.snd).snd.get (b.snd.fst.snd.inc k)

theorem fixed_leading (w : Fixed F W) (s : Fixed F S) (b : Fixed F B) :
    Fixed F (fun x => leading (W x) (B x) (segment (S x) (B x))) :=
  fixed_longer w.fst ((fixed_record s b (.num 0)).fst.dec b.snd.fst.fst)

theorem fixed_initialSum (w : Fixed F W) (s : Fixed F S) (b : Fixed F B) (j : Fixed F J) :
    Fixed F (fun x => initialSum (W x) (J x) (B x) (segment (S x) (B x))) :=
  fixed_increase w.snd j b.fst.fst (fixed_leading w s b) b.snd.snd.fst

theorem fixed_cell (w : Fixed F W) (s : Fixed F S) (b : Fixed F B)
    (j : Fixed F J) (k : Fixed F K) :
    Fixed F (fun x => writeCell (W x) (J x) (B x) (segment (S x) (B x)) (K x)) := by
  have r := fixed_record s b k
  have u := k.eq (.num 0)
  have a := u.by_test (fixed_leading w s b)
    (r.fst.dec (fixed_record s b (k.dec (.num 1))).fst)
  have q := u.by_test b.fst.fst b.fst.snd
  have p := u.by_test b.snd.snd.fst (.lit 0)
  have g := fixed_increase (fixed_initialSum w s b j) j b.fst.snd
    (r.fst.dec (fixed_record s b (.num 0)).fst) (.lit 0)
  exact a.pair (q.pair (p.pair (r.snd.pair g)))

theorem fixed_visible (w : Fixed F W) (s : Fixed F S) (b : Fixed F B) (t : Fixed F L) :
    Fixed F (fun x => visibleLength (W x) (B x) (segment (S x) (B x)) (L x)) := by
  have r := fixed_count s b
  exact (r.eq (.num 0)).by_test (fixed_longer w.fst (t.dec b.snd.fst.fst))
    (t.dec (fixed_record s b (r.dec (.num 1))).fst)

theorem fixed_peek (d : Fixed F D) (s : Fixed F S) (h : Fixed F H)
    (b : Fixed F B) (j : Fixed F J) :
    Fixed F (fun x => peek (H x) (J x) (B x) (segment (S x) (B x)) (D x).2.2 (S x).1.1) := by
  have r := fixed_count s b
  have n := h.snd.fst.inc r
  have w := fixed_foot h
  have a := fixed_load d.snd.snd (fixed_cell w s b j (r.dec (.num 1)))
  have p := (r.eq (.num 0)).by_test h.snd.snd (h.snd.snd.put (n.dec (.num 1)) a)
  exact (fixed_visible w s b s.fst.fst).pair (n.pair p)

end NR53.Front.Archive.Wide
