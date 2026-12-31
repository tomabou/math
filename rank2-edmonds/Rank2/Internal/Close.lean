import Rank2.Internal.Fault

/-! Materialize the final normalized table by the random-access
reader and dispatch the panel tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

def collect {D : Wire} {m : ℕ} (R : Reader D m) : Code D (TableW m) :=
  .tab (fun i => .tab (fun t => R (.addr i) (.addr t)))

def collectW (m w : ℕ) := m*(m*(w+2)+2)

theorem collect_ok {D : Wire} {m w h : ℕ} {R : Reader D m} {K : Type} [Field K]
    [DecidableEq K] {g : Gauge K} {X : D K} {W : Cells m K} (hr : Reads g R X W w h) :
    Cost g (collect R) X W (collectW m w) h := by
  have he := Cost.table (I := Fin m) (B := Table (Fin m) Box)
    (p := fun i => .tab (fun t => R (.addr i) (.addr t))) (v := W)
    (fun i => Cost.table (I := Fin m) (B := Box) (p := fun t => R (.addr i) (.addr t))
      (v := W i) (fun t => hr (at_const g X i) (at_const g X t)))
  rw [Fintype.card_fin] at he; exact he

namespace Board
open Transfer Pencil BoolMM
open Bridge (Twin)
open Cut (AddrV)

variable {m d L b h j w : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A C S R : Mid m K} {c : Fin m → K} {z : Fin d → K} {W : Cells m K}
    {k : Fin m} {Y : Twin m L K} {T : Ticket m} {f : Parents m} {n : Count}
    {M : Library d m} {H : Polynomial ℕ}

def fill (d m L : ℕ) : Code (Buffer d m L) (Panel.Data d m) :=
  .pair (grid .arg) (.pair ((scheme .arg).seq .fst)
    (.pair (Plan.name (scheme .arg) 0) (collect (reader .arg))))

def fillW (m L : ℕ) := 2 + collectW m (normW L)
def fillH (b j L : ℕ) := max b (normH L j)

theorem Good.fill_ok (hg : Good g b h j z k c W T f n A C Y S R) :
    Cost g (fill d m L) (pack z k c T f Y)
      (Panel.data z (leaves k) (T.sites 0) (face (advance A S) k))
      (fillW m L) (fillH b j L) := by
  have hp := Peek.arg (A := Buffer d m L) g (pack z k c T f Y)
  have ht := Good.scheme_ok hp
  have hc := collect_ok (hg.reader_ok hp)
  exact ((hg.grid_ok hp).pair ((ht.left.cost (Cut.low_mask g (leaves k))).pair
    ((Plan.name_ok ht 0).pair hc))).weaken (by unfold fillW; omega) (by unfold fillH; omega)

def close (L : ℕ) (o : Fin m) (M : Library d m) : Tail d m L :=
  .pair (pos .arg) (.seq (fill d m L) (Panel.finish o M))

def closeW (m L w : ℕ) := fillW m L + Panel.finishW m w
def closeH (m L b j : ℕ) (H : Polynomial ℕ) :=
  max j (max (fillH b j L) (Panel.finishH m b (fillH b j L) H))

theorem close_ok (L : ℕ) (o : Fin m) (hm : Rich K) (hl : BoolMM.Correct M w H) :
    Closes g b h j z k c W T (fun _ => m) A C 0 (close L o M)
      (closeW m L w) (closeH m L b j H) := by
  rintro _ ⟨f,Y,S,R,hg,_,rfl⟩
  have hp := Peek.arg (A := Buffer d m L) g (pack z k c T f Y)
  have hu := hp.right.right.left.left.cost (h := j)
    (fun i => (hg.records.lowU i).trans hg.records.sizes.2.1)
  have ht := hg.fill_ok
  have hv : Panel.View g b (fillH b j L) .arg
      (Panel.data z (leaves k) (T.sites 0) (face (advance A S) k))
      z (leaves k) (T.sites 0) (face (advance A S) k) :=
    ⟨Peek.arg ..,hg.alphabet,ht.low.2.2.2⟩
  obtain ⟨s,hs,hf⟩ := Panel.finish_ok hv
    (fun h => hg.pace.valid.anchor hg.pace.draft (hg.pace.finish h)) o hl
  exact ⟨_,(hu.pair (ht.seq hs)).weaken (by unfold closeW; omega) le_rfl,S,R,
    by change Resolves A (scales (amp Y.u c)) S; rw [← hg.records.scale]; exact hg.records.upper,
    hg.records.lower,hf.broken hm hg.live hg.pace⟩

end Board
end Rank2.Internal.Star
