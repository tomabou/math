import Rank2.Internal.BuildRequest

/-! Select a universal vertex in quadratic time if one exists.
The resulting program uses the residual solver only in the other
case. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Frag
open Rank2.Internal.Star (Kit Fee)
open Rank2.Internal.Star.Board (assemble assembleH assembleW assembled assemble_ok solve solveW)

variable {d m h L w : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {a : Left m K} {C : Mid m K} {b : Right m K} {z : Fin d → K}
    {E : Kit d m L} {F : Fee} {k : Fin m} {need : Bool}
    {P : Polynomial ℕ} {q : RawSolver d m}

def ResidualCorrect (need : Bool) (q : RawSolver d m) (w : ℕ) (P : Polynomial ℕ) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
    (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K),
    Admissible g h z a C b → 0 < m → NoCenter (Rect.normal a C b) →
    Yields g q (normalized z a C b) (RightAnswer need a C b) w (P.eval (h+d+m))

def ResidualSpeed (need : Bool) (s : ℝ) :=
  ∃ (c : ℕ) (D : ℝ) (P : Polynomial ℕ), 0 < D ∧
    ∀ d m : ℕ, c*width m ^ 2 ≤ d → ∃ (q : RawSolver d m) (w : ℕ),
      ResidualCorrect need q w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^s

def incident (d : ℕ) (k i : Fin m) : Code (DenseRaw d m) Flag :=
  if i = k then .flag true else
    opposite (.isZero (.get (.atIdx (.atIdx .snd i) k) 1 0))

def wholeF (d : ℕ) (k : Fin m) : Code (DenseRaw d m) Flag :=
  every (incident d k)

def atCenter (need : Bool) (E : Kit d m L) (hL : 0 < L) (o : Fin m)
    (hd : 6 ≤ d) (k : Fin m) : RawSolver d m :=
  .keep (.addr k) (.seq (assemble d m) (solve need E hL o hd))

def reduce (need : Bool) (E : Kit d m L) (hL : 0 < L) (o : Fin m)
    (hd : 6 ≤ d) (q : RawSolver d m) : Atom d m :=
  .seq (prepareRaw d m)
    (seek (wholeF d) (atCenter need E hL o hd) q)

def centerW (need : Bool) (m L : ℕ) (F : Fee) :=
  1 + (assembleW m + solveW need m L F)
def centerH (m L h : ℕ) (F : Fee) :=
  max (assembleH h) (Star.Board.solveH m L (assembleH h) F)

def fullW (need : Bool) (m L w : ℕ) (F : Fee) :=
  prepareW m + (m*(m*13+1+1)+(w+centerW need m L F))
def fullH (m L h d : ℕ) (F : Fee) (P : Polynomial ℕ) :=
  let b := cellsH h
  max b (max (centerH m L b F) (P.eval (b+d+m)))

namespace Admissible
variable (hi : Admissible g h z a C b)
include hi

theorem incident_ok (k i : Fin m) : Tests g (incident d k i) (normalized z a C b)
    (i ≠ k → Rect.normal a C b i k 1 0 ≠ 0) 11 h := by
  rw [incident]
  by_cases he : i = k
  · rw [ite_eq_left he]
    exact ⟨true,(Cost.flag ..).weaken (by decide) (Nat.zero_le _),by simp [he]⟩
  rw [ite_eq_right he,imp_iff_right he]
  have hp := Peek.snd (A := Raw d m) (B := Star.TableW m)
    g (z,a,C,b) (Rect.normal a C b)
  have ht := (((hp.cost hi.low.2).get i).get k).cell 1 0
  exact (Tests.make ht.test decide_eq_true_iff).opposite

theorem whole_ok (k : Fin m) :
    Tests g (wholeF d k) (normalized z a C b) (Whole (Rect.normal a C b) k) (m*13+1) h := by
  have he := Tests.every (hi.incident_ok k)
  rw [Fintype.card_fin] at he; exact he

theorem center_ok (need : Bool) (he : E.Valid F) (hL : 0 < L) (o : Fin m) (hd : 6 ≤ d)
    (hk : Whole (Rect.normal a C b) k) :
    Yields g (atCenter need E hL o hd k) (normalized z a C b) (RightAnswer need a C b)
      (centerW need m L F) (centerH m L h F) :=
  (Yields.keep (Cost.addr (A := DenseRaw d m) g (normalized z a C b) k)
    (Yields.seq (assemble_ok hi k) ((assembled hi hk).solve_ok he hL o hd need))).weaken
      le_rfl (by unfold centerH; omega)

end Admissible

theorem reduce_ok (he : E.Valid F) (hL : 0 < L) (o : Fin m) (hd : 6 ≤ d)
    (hq : ResidualCorrect need q w P) {Q : Polynomial ℕ}
    (hh : ∀ h, fullH m L h d F P ≤ Q.eval (h+d+m)) :
    AtomCorrect need (reduce need E hL o hd q) (fullW need m L w F) Q := by
  intro K _ _ g h z a C b hz h₂ ha hc hb hl hv hm hp hn
  have ht := prepareRaw_ok hz ha hc hb
  have hi : Admissible g (cellsH h) z a C b :=
    ⟨h₂.trans (le_max_left ..),ht.low,hz.1,hl,hv,hp,hn⟩
  let H := fullH m L h d F P
  have hh' : cellsH h ≤ H := le_max_left ..
  have hh₁ : centerH m L (cellsH h) F ≤ H := (le_max_left ..).trans (le_max_right ..)
  have hh₂ : P.eval (cellsH h+d+m) ≤ H := (le_max_right ..).trans (le_max_right ..)
  have hg := Yields.seek (R := RightAnswer need a C b)
    (q := atCenter need E hL o hd) (r := q) (w' := w+centerW need m L F)
    (fun i => (hi.whole_ok i).weaken le_rfl hh')
    (fun i h => (hi.center_ok need he hL o hd h).weaken (Nat.le_add_left ..) hh₁)
    (fun h => (hq K g (cellsH _) z a C b hi hm h).weaken (Nat.le_add_right ..) hh₂)
  rw [Fintype.card_fin] at hg
  exact (Yields.seq ht hg).weaken le_rfl ((max_le hh' le_rfl).trans (hh h))

end Rank2.Internal.Cut
