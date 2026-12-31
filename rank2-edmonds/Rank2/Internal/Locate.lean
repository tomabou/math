import Rank2.Internal.ByTriple

/-! Search for an induced path once growth has made both colors connected. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Panel
open Cut Frag BoolMM

variable {m d w h b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {W : Cells m K} {V : Set (Fin m)} {z : Fin d → K}
    {v : Fin m} {L : Library d m} {H : Polynomial ℕ}

def high (d m : ℕ) : Code (TripleSource (Data d m) m) (Board.Spots m) :=
  record a3 (anchor .fst) a1 a2
def low (d m : ℕ) : Code (TripleSource (Data d m) m) (Board.Spots m) :=
  record (anchor .fst) a2 a1 a3

def locate (o : Fin m) (L : Library d m) : Code (Data d m) (Board.Spots m) :=
  byTriple (forkF .arg o L true) (high d m)
    (byTriple (forkF .arg o L false) (low d m) (rectangle d o))

def locateW (m w : ℕ) :=
  Scout.seekW m time w + (1+(Scout.seekW m time w + (1+(bestW m m + cornerW m))))

variable (hv : View g b h .arg (data z V v W) z V v W)

theorem view_left (hv : View g b h .arg (data z V v W) z V v W)
    (i t j : Fin m) :
    View g b h (.fst : Code (TripleSource (Data d m) m) _)
        (data z V v W,true,i,t,j) z V v W :=
  ⟨Peek.fst ..,hv.alphabet,hv.low⟩

theorem locate_ok (hv : View g b h .arg (data z V v W) z V v W)
    (ha : Anchor W V v) (o : Fin m) (hl : BoolMM.Correct L w H) :
    Yields g (locate o L) (data z V v W) (Located W V) (locateW m w) (peak h) := by
  have hn : 72 ≤ bestW m m + cornerW m := by unfold cornerW finalW; omega
  rw [locate,locateW,← max_self (peak h)]
  refine byTriple_ok (hv.fork_ok o hl true) ?_ ?_
  · intro i t j hf
    exact ⟨_,(record_ok (at3 g _ i t j) (view_left hv i t j).anchor_ok
      (at1 g _ i t j) (at2 g _ i t j)).weaken (by omega) (Nat.zero_le _),ha.fork_high hf⟩
  · intro hh
    rw [← max_self (peak h)]
    refine byTriple_ok (hv.fork_ok o hl false) ?_ ?_
    · intro i t j hf
      exact ⟨_,(record_ok (view_left hv i t j).anchor_ok (at2 g _ i t j) (at1 g _ i t j)
        (at3 g _ i t j)).weaken hn (Nat.zero_le _),ha.fork_low hf⟩
    · intro hf
      apply rectangle_ok hv ha
      intro u i j t
      cases u
      · exact hf i t j
      · exact hh i t j

end Rank2.Internal.Star.Panel
