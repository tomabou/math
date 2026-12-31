import Rank2.Internal.Board

/-! Writing the two simultaneous updates. The selected site is
decoded by a linear scan; one static-site update then executes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Board
open Transfer Pencil
open Bridge (Twin Side)
open Cut (AddrV)
open Frag

abbrev Change (d m L : ℕ) := Both (Buffer d m L) (Both (AddrV m) Scalar)

variable {m d L b h j N w H : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A C S R : Mid m K} {c : Fin m → K} {z : Fin d → K} {W : Cells m K}
    {k r : Fin m} {Y : Twin m L K} {T : Ticket m} {f : Parents m} {n : Count}
    {t : K} {G : Book.Rebuild m L}

def append (l : Fin L) (r : Fin m) : Code (Change d m L) (Pair m L) :=
  let v : Code (Change d m L) Scalar := .seq .snd .snd
  .pair (.seq (.pair (raw .fst) v) (Bridge.Storage.single l r))
    (.seq (.pair (upper .fst) (.mul ((coeff .fst).atIdx r) v)) (Bridge.Storage.single l r))

def test (i : Fin m) : Code (Change d m L) Flag :=
  .seq (.pair (.addr i) (.seq .snd .fst)) (Bridge.Scene.same m)

def commit (l : Fin L) : Code (Change d m L) (Pair m L) :=
  seek test (append l) (page .fst)

def appendW (m L : ℕ) := Bridge.Storage.pushW m L + 3
def appendH (L j : ℕ) := max 12 (Bridge.Storage.pushH L j)
def commitW (m L : ℕ) := m*14 + appendW m L

def refresh (G : Book.Rebuild m L) : Code (Buffer d m L) (Buffer d m L) :=
  let x := (raw .arg : Code (Buffer d m L) (Side m L))
  let y := (upper .arg : Code (Buffer d m L) (Side m L))
  .pair (.seq .arg .fst) (.pair (scheme .arg)
    (.pair (.pair (x.seq .fst) ((x.seq .snd).seq (Book.rebuild G)))
      (.pair (y.seq .fst) ((y.seq .snd).seq (Book.rebuild G)))))

namespace Good

variable (hg : Good g b h j z k c W T f n A C Y S R)
include hg

theorem append_ok (ht : height g t ≤ b) (l : Fin L) (r : Fin m) :
    Cost g (append l r) (pack z k c T f Y,r,t) (pair (scaled Y l r (c r) t))
      (appendW m L) (appendH L j) := by
  have h₀ := Peek.fst (A := Buffer d m L) (B := Both (AddrV m) Scalar)
    g (pack z k c T f Y) (r,t)
  have h₁ := Peek.snd (A := Buffer d m L) (B := Both (AddrV m) Scalar)
    g (pack z k c T f Y) (r,t)
  have hd := h₀.right.right.left.cost hg.pair_low.1
  have he := h₀.right.right.right.cost hg.pair_low.2
  have hh := h₀.left.right.right.left.cost (h := b) hg.records.limits.coords
  have hv := h₁.right.cost (h := b) ht
  have hm := (hh.get r).mul hv
  have hb := hg.records.sizes.1.trans hg.records.height
  have hc := (hg.records.coeff ht r).trans hg.records.height
  obtain ⟨ha,ha'⟩ := hg.records.diffs ht r
  have hx := (hd.pair hv).seq
    (Bridge.Storage.single_ok hg.pair_low.1.1 hg.records.lowD (ht.trans hb) ha l)
  have hy := (he.pair hm).seq
    (Bridge.Storage.single_ok hg.pair_low.2.1 hg.records.lowE hc ha' l)
  have hbound : Book.factorH j ≤ Bridge.Storage.pushH L j := Book.appendH_ge .. 
  have h₃ := hg.records.limits.bounds
  have h₄ := hg.records.height
  exact (hx.pair hy).weaken (by unfold appendW Bridge.Storage.pushW; omega)
    (by unfold appendH; omega)

theorem commit_ok (ht : height g t ≤ b) (l : Fin L) (r : Fin m) :
    Cost g (commit l) (pack z k c T f Y,r,t) (pair (scaled Y l r (c r) t))
      (commitW m L) (appendH L j) := by
  have h₁ := (Peek.snd (A := Buffer d m L) (B := Both (AddrV m) Scalar)
    g (pack z k c T f Y) (r,t)).left.cost (h := 0) trivial
  have hh (i : Fin m) : Tests g (test i) (pack z k c T f Y,r,t) (i = r) 13 (appendH L j) :=
    (Tests.equal (Cost.addr g _ i) h₁).weaken le_rfl (le_max_left ..)
  have he := Yields.seek (q := append l) (r := page .fst)
    (R := fun x => x = pair (scaled Y l r (c r) t)) (w' := appendW m L)
    hh (fun i hi => by subst i; exact ⟨_,hg.append_ok ht l r,rfl⟩)
    (fun h => (h r rfl).elim)
  obtain ⟨_,hc,rfl⟩ := he
  rw [Fintype.card_fin] at hc
  exact hc

theorem refresh_ok (hf : MM.Valid G w H) (hi : m*2+1 ≤ N) (hl : L*2 ≤ N) :
    Cost g (refresh G) (pack z k c T f Y) (pack z k c T f Y.reset)
      (Bridge.Storage.refreshW m L w) (Bridge.Storage.refreshH N H j) := by
  have ha := Peek.arg (A := Buffer d m L) g (pack z k c T f Y)
  have hs := ha.left.cost hg.setup_low
  have hp := ha.right.left.cost (Plan.low g k T f)
  have hu := ha.right.right.left.left.cost hg.pair_low.1.1
  have hv := ha.right.right.right.left.cost hg.pair_low.2.1
  have hx := (ha.right.right.left.right.cost hg.records.lowD).seq
    (Book.rebuild_ok hg.records.lowD hf hi hl)
  have hy := (ha.right.right.right.right.cost hg.records.lowE).seq
    (Book.rebuild_ok hg.records.lowE hf hi hl)
  exact (hs.pair (hp.pair ((hu.pair hx).pair (hv.pair hy)))).weaken
    (by unfold Bridge.Storage.refreshW; omega)
    (by unfold Bridge.Storage.refreshH Book.denseH; omega)

end Good
end Rank2.Internal.Star.Board
