import Rank2.Internal.FocusSolve

/-! A single verified pass suffices at the enlarged bag. At the
original bag it is followed by the exposed obstruction search. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Polynomial
open Rank2.Prime (Edge clean)

variable {K : Type} [Field K] [DecidableEq K] {m n d h w j H : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {P : ℕ[X]} {q : Pool d m}
    {f p : Fin m → Fin m} {σ : Fin n → Fin m} {r : Directory m}
    {o x y v : Fin m} {D : Inspect (Focus d m) m}

def single (q : Pool d m) : Inspect (Booklet d m) m :=
  .keep (survey d m) (verify q)

def singleW (m w : ℕ) := surveyW m + verifyW m w
def singleH (P : ℕ[X]) (m h d : ℕ) := max (surveyH h) (verifyH P m h d)

theorem single_ok (hi : Setup g h z a C b) (hr : Lists r σ)
    (hf : Frame (Rect.normal a C b) f σ)
    (hm : Marked (view (Rect.normal a C b) σ))
    (hq : Library q w P) :
    Checks g (single q) (booklet z a C b r f) a C b (Passed (Rect.normal a C b) f σ)
      (singleW m w) (singleH P m h d) := by
  obtain ⟨p,hp,hv⟩ := survey_ok hi r hf
  exact (Checks.keep hv (verify_ok hi hr hf hm hp hq)).imp
    (fun h => hf.pass h.1 hp h.2)

def obstruct (hd : 6 ≤ d) (o : Fin m) (q : Pool d m) (D : Inspect (Focus d m) m) :
    Inspect (Readout d m) m :=
  chain (verify q) (.keep (.seq .snd (locate o)) (proceed hd q D))

def obstructionW (m w j : ℕ) := verifyW m w + (1+(locateW m+proceedW m w j))
def obstructionH (P : ℕ[X]) (m h d H : ℕ) :=
  max (verifyH P m h d) (max 12 (proceedH P m h d H))

theorem obstruct_ok (hi : Setup g h z a C b) (hd : 6 ≤ d) (o : Fin m)
    (he : Expose.Reveal) (hq : Library q w P) (hD : Focused g D z a C b j H)
    (ha : Atomic (system hi.pairwise hi.active) Set.univ)
    (hn : ¬Naji.Prime (Edge (Rect.normal a C b)))
    (hr : Lists r σ) (hc : Bag.Cluster (Edge (Rect.normal a C b)) x y v f)
    (hs : Slots (Bag.heads f) σ) (hm : Marked (view (Rect.normal a C b) σ))
    (hp : Pivots (Rect.normal a C b) f p) :
    Checks g (obstruct hd o q D) (output z a C b r f p) a C b False
      (obstructionW m w j) (obstructionH P m h d H) := by
  have hf := of_cluster hc hs
  unfold obstruct obstructionW obstructionH
  refine (verify_ok hi hr hf hm hp hq).next ?_
  rintro ⟨hv,ht⟩
  obtain ⟨⟨⟨u,t⟩,k,l⟩,hc',hb⟩ := locate_ok g hf hp (alternates hi.pairwise hi.active) ht o ha hn
  have hl := Peek.snd (A := Booklet d m) (B := Flags m)
    g (booklet z a C b r f) (flags (Rect.normal a C b) f p)
  exact Checks.keep (hc'.pull hl)
    (proceed_ok hi hd he hq hD hr hc hf hp (u := u) (t := t) (k := k) (l := l) hb hv)

def examine (hd : 6 ≤ d) (o : Fin m) (q : Pool d m) (D : Inspect (Focus d m) m) :
    Inspect (Booklet d m) m := .keep (survey d m) (obstruct hd o q D)
def examineW (m w j : ℕ) := surveyW m + obstructionW m w j
def examineH (P : ℕ[X]) (m h d H : ℕ) := max (surveyH h) (obstructionH P m h d H)

theorem examine_ok (hi : Setup g h z a C b) (hd : 6 ≤ d) (o : Fin m)
    (he : Expose.Reveal) (hq : Library q w P) (hD : Focused g D z a C b j H)
    (ha : Atomic (system hi.pairwise hi.active) Set.univ)
    (hn : ¬Naji.Prime (Edge (Rect.normal a C b)))
    (hr : Lists r σ) (hc : Bag.Cluster (Edge (Rect.normal a C b)) x y v f)
    (hs : Slots (Bag.heads f) σ) (hx : defect (Rect.normal a C b) x y ≠ 0) :
    Checks g (examine hd o q D) (booklet z a C b r f) a C b False
      (examineW m w j) (examineH P m h d H) := by
  have hf := of_cluster hc hs
  obtain ⟨p,hp,hv⟩ := survey_ok hi r hf
  exact Checks.keep hv (obstruct_ok hi hd o he hq hD ha hn hr hc hs
    (hf.mark hc.xmem hc.ymem hx) hp)

end Rank2.Internal.Sack
