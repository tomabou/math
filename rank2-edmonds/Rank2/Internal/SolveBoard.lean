import Rank2.Internal.Translate

/-! The decision run stops after inspection. For a positive flag we
prove its correctness by the existence of the second, longer run. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Board
open Pencil Transfer Surface BoolMM
open Cut (RightAnswer)

variable {m d w h b j L : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A C : Mid m K} {z : Fin d → K} {c : Fin m → K}
    {k : Fin m} {s : Names m} {a : Left m K} {e : Right m K} {u : Bool}
    {E : Kit d m L} {F : Fee}

def win (E : Kit d m L) (hL : 0 < L) (o : Fin m) (hd : 6 ≤ d) :
    Code (Tagged d m) (Point m) :=
  .seq (.pair .fst (.seq (.pair (.seq .fst .snd) .snd) (respond E hL o))) (translate E hd)

def winW (m L : ℕ) (F : Fee) := respondW m L F + Short.recoverW m 5 F
def winH (m L b : ℕ) (F : Fee) :=
  let h := max b (respondH m L b F)
  max h (Short.recoverH h 5 F)

def answer (need : Bool) (E : Kit d m L) (hL : 0 < L) (o : Fin m) (hd : 6 ≤ d) :
    Code (Tagged d m) (Cut.Prediction m) :=
  .cond (.seq .snd .fst)
    (.pair (.flag true) (if need then win E hL o hd else origin m))
    (.pair (.flag false) (origin m))

def solve (need : Bool) (E : Kit d m L) (hL : 0 < L) (o : Fin m) (hd : 6 ≤ d) :
    Code (Request d m) (Cut.Prediction m) :=
  .keep (.seq .snd (pretest o E.library)) (answer need E hL o hd)

def extra (need : Bool) (m L : ℕ) (F : Fee) := if need then winW m L F else 0

def answerW (need : Bool) (m L : ℕ) (F : Fee) := 2+(m*3+extra need m L F)
def answerH (m L b : ℕ) (F : Fee) := max 2 (winH m L b F)

def solveW (need : Bool) (m L : ℕ) (F : Fee) :=
  Panel.initialW m F.bool + answerW need m L F
def solveH (m L b : ℕ) (F : Fee) :=
  max (max b (Panel.peak b)) (answerH m L b F)

namespace Assembled
variable (ha : Assembled g b z a C e k c A) (he : E.Valid F)
    (hL : 0 < L) (o : Fin m) (hd : 6 ≤ d)
include ha he

theorem win_ok (hv : Panel.Verdict A k (face A k) (true,u,s)) :
    Yields g (win E hL o hd) (request z a C e k c A,true,u,s)
      (Witness a C e) (winW m L F) (winH m L b F) := by
  obtain ⟨⟨v,t⟩,hc,hh⟩ := ha.toFit.respond_ok he hL o hv
  have hp := Peek.fst (A := Request d m) (B := Panel.Receipt m)
    g (request z a C e k c A) (true,u,s)
  have hq := Peek.snd (A := Request d m) (B := Panel.Receipt m)
    g (request z a C e k c A) (true,u,s)
  have ht := (hp.right.cost ha.low.2).pair
    (hq.cost (h := 0) ⟨trivial,trivial,fun _ => trivial⟩)
  have hu := (hp.cost ha.low).pair (ht.seq hc)
  have hu' := hu.weaken (show _ ≤ respondW m L F by omega)
    (show _ ≤ max b (respondH m L b F) by omega)
  exact Yields.seq hu' (ha.translate_ok he hd hh (le_max_left ..) hu'.low.2.1)

theorem answer_ok (need : Bool) {r : Bool}
    (hv : Panel.Verdict A k (face A k) (r,u,s)) :
    Yields g (answer need E hL o hd) (request z a C e k c A,r,u,s)
      (RightAnswer need a C e) (answerW need m L F) (answerH m L b F) := by
  let X : Tagged d m K := (request z a C e k c A,r,u,s)
  have hp := (Peek.snd (A := Request d m) (B := Panel.Receipt m)
    g (request z a C e k c A) (r,u,s)).left.cost (h := 0) trivial
  have hh := origin_ok (D := Tagged d m) g X m
  have hf := Cost.flag (A := Tagged d m) g X false
  have ht := Cost.flag (A := Tagged d m) g X true
  cases r
  · exact ⟨_,(hp.cond (p := .pair (.flag true) (if need then win E hL o hd else origin m))
      (q := .pair (.flag false) (origin m)) (hf.pair hh)).weaken
      (by unfold answerW; omega) (by unfold answerH; omega),.inl ⟨rfl,ha.accept hv⟩⟩
  · obtain ⟨v,hc,hw⟩ := ha.win_ok he hL o hd hv
    cases need
    · exact ⟨_,(hp.cond (p := .pair (.flag true) (origin m))
        (q := .pair (.flag false) (origin m)) (ht.pair hh)).weaken
        (by unfold answerW; omega) (by unfold answerH; omega),
        .inr ⟨rfl,Cut.above hw,by simp⟩⟩
    · exact ⟨_,(hp.cond (p := .pair (.flag true) (win E hL o hd))
        (q := .pair (.flag false) (origin m)) (ht.pair hc)).weaken
        (by unfold answerW; simp [extra]; omega) (by unfold answerH; omega),
        .inr ⟨rfl,Cut.above hw,fun _ => hw⟩⟩

theorem solve_ok (need : Bool) :
    Yields g (solve need E hL o hd) (request z a C e k c A)
      (RightAnswer need a C e) (solveW need m L F) (solveH m L b F) := by
  obtain ⟨⟨r,u,s⟩,hc,hv⟩ := ha.toFit.pretest_ok o he.bool
  have hp := Peek.snd (A := Cut.Raw d m) (B := Body d m)
    g (z,a,C,e) (body z k c A C)
  exact Yields.keep (hc.pull hp) (ha.answer_ok he hL o hd need hv)

end Assembled
end Rank2.Internal.Star.Board
