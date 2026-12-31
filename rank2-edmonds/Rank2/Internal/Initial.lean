import Rank2.Internal.Inspect

/-! The decision panel runs only the pair, color, spectrum,
palette and order tests. Rejection supplies a tuple or a bad pair. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Panel
open Cut Frag BoolMM

variable {m d w h b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {W : Cells m K} {z : Fin d → K} {i j v k : Fin m}
    {L : Library d m} {H : Polynomial ℕ} {A : Mid m K}

abbrev Half (d m : ℕ) := TripleSource (Data d m) m
abbrev Full (d m : ℕ) := TripleSource (Half d m) m

def second (o : Fin m) (L : Library d m) : Code (Half d m) (Receipt m) :=
  byTriple (seekTint .fst false o)
    (inspect (.seq .fst .fst) o L (.seq .fst a1) (.seq .fst a3) a1 a3)
    (done o)

def first (o : Fin m) (L : Library d m) : Code (Data d m) (Receipt m) :=
  byTriple (seekTint .arg true o) (second o L) (done o)

def initial (o : Fin m) (L : Library d m) : Code (Data d m) (Receipt m) :=
  seek (fun p : Fin m × Fin m => bad .arg p.1 p.2) (fun p => abort p.1 p.2) (first o L)

def secondW (m w : ℕ) := seekW m + (1+inspectW m w)
def firstW (m w : ℕ) := seekW m + (1+secondW m w)
def initialW (m w : ℕ) := m*m*(time+1)+firstW m w

variable (hv : View g b h .arg (data z (leaves k) v W) z (leaves k) v W)
    (hg : ∀ x ∈ leaves k, ∀ y ∈ leaves k, block A x y = W x y)
    (o : Fin m) (hl : BoolMM.Correct L w H)
include hv hg hl

theorem second_ok (hs : Sound W (leaves k)) (t : Fin m)
    (hr : Tint W (leaves k) true i t j) :
    Yields g (second o L) (data z (leaves k) v W,true,i,t,j) (Verdict A k W)
      (secondW m w) (peak h) := by
  let X := data z (leaves k) v W
  have ht := view_left hv i t j
  rw [second,secondW,← max_self (peak h)]
  refine byTriple_ok (ht.tint_ok false o) ?_ ?_
  · intro p l q hb
    have hu := (Peek.fst (A := Half d m) (B := BoolMM.Result m)
      g (X,true,i,t,j) (true,p,l,q)).left
    have hw : View g b h (.seq .fst .fst : Code (Full d m) _)
        ((X,true,i,t,j),true,p,l,q) z (leaves k) v W := ⟨hu,hv.alphabet,hv.low⟩
    exact hw.inspect_ok (at_left (at1 g X i t j) p l q) (at_left (at3 g X i t j) p l q)
      (at1 g _ p l q) (at3 g _ p l q) ⟨hs,hr,hb⟩ hg o hl
  · intro hn
    exact (done_ok g _ o (no_color false
      (fun x hx y hy he => hn x o y ⟨hx,hy,he⟩) hg) W).weaken
      (by unfold inspectW examineW orderW; omega) (Nat.zero_le _)

theorem first_ok (hs : Sound W (leaves k)) :
    Yields g (first o L) (data z (leaves k) v W) (Verdict A k W)
      (firstW m w) (peak h) := by
  rw [first,firstW,← max_self (peak h)]
  refine byTriple_ok (hv.tint_ok true o) (fun i t j => second_ok hv hg o hl hs t) ?_
  intro hn
  exact (done_ok g _ o (no_color true
    (fun x hx y hy he => hn x o y ⟨hx,hy,he⟩) hg) W).weaken
    (by unfold secondW inspectW examineW orderW; omega) (Nat.zero_le _)

theorem initial_ok :
    Yields g (initial o L) (data z (leaves k) v W) (Verdict A k W)
      (initialW m w) (peak h) := by
  unfold initial initialW
  rw [show m*m = Fintype.card (Fin m × Fin m) by simp]
  refine Yields.seek (T := fun p => Bad W (leaves k) p.1 p.2)
    (fun p => hv.bad_ok p.1 p.2) ?_ ?_
  · intro p hb
    exact (abort_ok g _ A hb).weaken
      (by unfold firstW secondW inspectW examineW orderW; omega) (Nat.zero_le _)
  · intro hn
    exact first_ok hv hg o hl (sound (fun x y => hn (x,y)))

end Rank2.Internal.Star.Panel
