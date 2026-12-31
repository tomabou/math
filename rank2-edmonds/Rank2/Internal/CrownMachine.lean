import Rank2.Internal.CrownScan

/-! Search for the universal vertex and pass a different vertex as
the fixed anchor for the path-finding panel. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Crown
open Polynomial Rank2.Internal.Star
open Cut (CrownReply CrownAnswer CrownSolver CrownCorrect DenseRaw Admissible normalized)
open Board (assembleW assembleH)
variable {m d n h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {W : Cells m K} {k i j : Fin m} {a : Left m K} {C : Mid m K} {b : Right m K}
    {s : Slots m} {z : Fin d → K} {L : BoolMM.Library d m} {P : ℕ[X]}

def other (hm : 5 ≤ m) (k : Fin m) : Fin m :=
  if k.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩

theorem other_mem (hm : 5 ≤ m) (k : Fin m) : other hm k ∈ leaves k := by
  change other hm k ≠ k
  intro e
  have h := congrArg Fin.val e
  unfold other at h
  split at h <;> simp only at h <;> omega

def reset (d : ℕ) (i : Fin m) : Code (Board.Request d m) (Panel.Data d m) :=
  let p : Code (Board.Request d m) (Panel.Data d m) := .seq .snd .fst
  .pair (p.seq .fst) (.pair (Panel.mask p) (.pair (.addr i) (((p.seq .snd).seq .snd).seq .snd)))

def prepare (hm : 5 ≤ m) (d : ℕ) (k : Fin m) : Code (DenseRaw d m) (Panel.Data d m) :=
  .keep (.addr k) (.seq (Board.assemble d m) (reset d (other hm k)))

def one (hm : 5 ≤ m) (L : BoolMM.Library d m) (k : Fin m) : CrownSolver d m :=
  .seq (prepare hm d k) (decide k L)

def run (hm : 5 ≤ m) (L : BoolMM.Library d m) : CrownSolver d m :=
  Frag.seek (Cut.wholeF d) (one hm L) (one hm L ⟨0,by omega⟩)

def work (m n : ℕ) := m*(m*13+1+1) + ((1+(assembleW m+1)) + decideW m n)
def peak (m h : ℕ) (P : ℕ[X]) :=
  max h (max (assembleH h) (decideH m (assembleH h) P))

theorem prepare_ok (hi : Admissible g h z a C b) (hm : 5 ≤ m)
    (hk : Cut.Whole (Rect.normal a C b) k) :
    Cost g (prepare hm d k) (normalized z a C b)
      (Panel.data z (leaves k) (other hm k) (leaf (Rect.normal a C b) k))
      (1+(assembleW m+1)) (assembleH h) := by
  have ha := Board.assembled hi hk
  have hc := Board.assemble_ok hi k
  let R := Board.request z a C b k (Board.systemWeight a C b k)
    (expand (Board.systemTable a C b k))
  have hp := (Peek.snd (A := Cut.Raw d m) (B := Board.Body d m) g (z,a,C,b)
    (Board.body z k (Board.systemWeight a C b k) (expand (Board.systemTable a C b k)) C)).left
  have ht := Cost.addr g (A := Board.Request d m) R (other hm k)
  have hq := (hp.left.cost ha.alphabet.2).pair ((hp.right.left.cost (Cut.low_mask g (leaves k))).pair
    (ht.pair (hp.right.right.right.cost ha.front)))
  exact ((Cost.addr g (A := DenseRaw d m) (normalized z a C b) k).keep
    (hc.seq hq)).weaken (by omega) (by omega)

theorem run_ok (hm : 5 ≤ m) (hr : threshold ≤ d) (hl : BoolMM.Correct L n P)
    {Q : ℕ[X]} (hh : ∀ h, peak m h P ≤ Q.eval (h+d+m)) :
    CrownCorrect (run hm L) (work m n) Q := by
  intro K _ _ g h z a C b hi hp hf he
  have hr' := Star.rich hi.symbols hr
  have hb : h ≤ peak m h P := le_max_left ..
  unfold run work
  refine (Yields.seek (R := CrownAnswer a C b) (q := one hm L)
    (r := one hm L ⟨0,by omega⟩) (w' := 1+(assembleW m+1)+decideW m n)
    (fun i => (hi.whole_ok i).weaken le_rfl hb) ?_ ?_).weaken (by simp) (hh h)
  · intro k hk
    have hu := prepare_ok hi hm hk
    have hc' : Strong (Rect.normal a C b) k := ⟨⟨center hi.pairwise hi.active hk,hf⟩,hp⟩
    have hv : Panel.View g (assembleH h) (assembleH h) .arg
        (Panel.data z (leaves k) (other hm k) (leaf (Rect.normal a C b) k))
        z (leaves k) (other hm k) (leaf (Rect.normal a C b) k) :=
      ⟨Peek.arg ..,⟨hi.symbols,hu.low.1⟩,hu.low.2.2.2⟩
    exact (Yields.seq hu (decide_ok (other_mem hm k) hv hl hr' hi.pairwise hi.active hc')).weaken
      le_rfl (le_max_right ..)
  · intro hn
    obtain ⟨k,hk⟩ := he
    exact (hn k hk).elim

end Rank2.Internal.Crown

