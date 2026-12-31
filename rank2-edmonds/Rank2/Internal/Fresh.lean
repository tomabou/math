import Rank2.Internal.Translation

/-! A single unrestricted displaced solve after exposure. The entire
numerical failure solver is independent of the prime routine used
inside exposure, if any. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Polynomial Transfer Pencil

abbrev Candidate (d m : ℕ) := Both (DenseRaw d m) (Emergence m)
abbrev Answered (d m : ℕ) := Both (Candidate d m) (Face m)

variable {K : Type} [Field K] [DecidableEq K] {m d h w j i L : ℕ}
    {a : Left m K} {b : Right m K} {C S : Mid m K}
    {g : Gauge K} {z : Fin d → K} {P Q : ℕ[X]} {q : Pool d m}
    {o : Fin m} {D : Inspect (Focus d m) m} {v : Fin 3 → Fin m} {u : Fin m → K}
    {E : Star.Kit d m L} {F : Star.Fee}

def FocusCorrect (D : Inspect (Focus d m) m) (j : ℕ) (Q : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (z : Fin d → K)
    (a : Left m K) (C : Mid m K) (b : Right m K), Setup g h z a C b →
    Focused g D z a C b j (Q.eval (h+d+m))

def FocusSpeed (s : ℝ) :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d m : ℕ, 5 ≤ m → c*width m ^ 2 ≤ d → ∃ (q : Inspect (Focus d m) m) (w : ℕ),
      FocusCorrect q w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^s

def candidate (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K)
    (u : Fin m → K) (v : Fin 3 → Fin m) : Candidate d m K :=
  (normalized z a C b,u,v)

def answered (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K)
    (u : Fin m → K) (v : Fin 3 → Fin m) (S : Mid m K) : Answered d m K :=
  (candidate z a C b u v,Surface.point a C S b)

def newInput (d m : ℕ) : Code (Answered d m) (Rooted d m) :=
  let z : Code (Answered d m) (Point d) := .seq (.seq (.seq .fst .fst) .fst) .fst
  .pair (refresh z .snd) (.seq (.seq .fst .snd) .snd)

def moved (hm : 5 ≤ m) (hd : 6 ≤ d) (o : Fin m) (q : Pool d m)
    (D : Inspect (Focus d m) m) : Inspect (Answered d m) m :=
  .seq (newInput d m) (atRoots hm hd o q D)

def fresh (hm : 5 ≤ m) (hd : 6 ≤ d) (o : Fin m) (q : Pool d m)
    (D : Inspect (Focus d m) m) : Inspect (Answered d m) m :=
  translate (.seq (.seq .fst .snd) .fst) .snd (moved hm hd o q D)

def movedW (m w j : ℕ) := refreshW m + atRootsW m w j
def movedH (P Q : ℕ[X]) (m h d : ℕ) :=
  max (cellsH h) (atRootsH P m (cellsH h) d (Q.eval (cellsH h+d+m)))

theorem moved_ok (hm : 5 ≤ m) (hd : 6 ≤ d) (ho : o.val = 0)
    (he : Expose.Reveal) (hq : Library q w P) (hD : FocusCorrect D j Q)
    (hz : Stage.Alphabet g h z) (h₂ : 2 ≤ h)
    (hs : Small g h (Surface.point a C S b))
    (hv : Ready (moveL C S a) (advance C S) (moveR C S b) v) (u : Fin m → K) :
    Checks g (moved hm hd o q D) (answered z a C b u v S)
      (moveL C S a) (advance C S) (moveR C S b)
      (Vanishes (moveL C S a) (advance C S) (moveR C S b) (Support.all m) 0)
      (movedW m w j) (movedH P Q m h d) := by
  have hl := Peek.fst (A := Candidate d m) (B := Face m)
    g (candidate z a C b u v) (Surface.point a C S b)
  have hr := Cost.snd (A := Candidate d m) (B := Face m)
    (y := Surface.point a C S b) (g := g) (h := h) (candidate z a C b u v) hs
  have hx := refresh_ok (hl.left.left.left.cost (h := h) hz.2) hr hz.1 h₂
  have ht := hl.right.right.cost (h := 0) (fun _ => trivial)
  have hi : Admissible g (cellsH h) z (moveL C S a) (advance C S) (moveR C S b) :=
    ⟨h₂.trans (le_max_left ..),hx.low.1,hz.1,hv.pairwise,hv.active,hv.prime,hv.linked⟩
  have hg := atRoots_ok hi hm hd ho he hq (hD K g _ z _ _ _ (setup hi)) hv
  exact (Checks.seq (hx.pair ht) (Checks.answer hg)).weaken le_rfl
    (by unfold movedH; omega)

theorem fresh_ok (hm : 5 ≤ m) (hd : 6 ≤ d) (ho : o.val = 0)
    (he : Expose.Reveal) (hq : Library q w P) (hD : FocusCorrect D j Q)
    (hz : Stage.Alphabet g h z) (h₂ : 2 ≤ h)
    (hs : Small g h (Surface.point a C S b)) (hu : Stage.Bounded g h u)
    (hr : Resolves C (scales u) S)
    (hv : a*S*b = 0 → Ready (moveL C S a) (advance C S) (moveR C S b) v)
    (hn : ¬Vanishes a C b (Support.all m) 0) :
    Checks g (fresh hm hd o q D) (answered z a C b u v S) a C b False
      (translateW m (movedW m w j)) (translateH h (movedH P Q m h d)) := by
  have hl := Peek.fst (A := Candidate d m) (B := Face m)
    g (candidate z a C b u v) (Surface.point a C S b)
  have ht := hl.right.left.cost (h := h) hu
  have hm' := Cost.snd (A := Candidate d m) (B := Face m)
    (y := Surface.point a C S b) (g := g) (h := h) (candidate z a C b u v) hs
  exact (translate_ok ht hr hm' (fun e => moved_ok hm hd ho he hq hD hz h₂ hs (hv e) u)).imp
    (fun h => hn (vanishes_of_shift (Plain.global u) hr h.1 h.2))

end Rank2.Internal.Sack
