import Rank2.Internal.Five

/-! For a marked non-prime instance non-vanishing is known before
any numerical move. The optional witness routine is charged only
when the caller requests a point. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Polynomial

variable {K : Type} [Field K] [DecidableEq K] {m d h w t : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {need : Bool} {o : Fin m}
    {P Q : Polynomial ℕ} {q : PrimeSolver d m} {r : RawSolver d m}

def IrregularCorrect (need : Bool) (r : RawSolver d m) (w : ℕ) (P : ℕ[X]) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (z : Fin d → K)
    (a : Left m K) (C : Mid m K) (b : Right m K), Admissible g h z a C b →
    NoCenter (Rect.normal a C b) → Marked (Rect.normal a C b) →
    ¬Vanishes a C b (Support.all m) 0 →
    Yields g r (normalized z a C b) (RightAnswer need a C b) w (P.eval (h+d+m))

def IrregularSpeed (need : Bool) (s : ℝ) : Prop :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d m : ℕ, 5 ≤ m →
    c*width m ^ 2 ≤ d → ∃ (r : RawSolver d m) (w : ℕ), IrregularCorrect need r w P ∧
    (w:ℝ) ≤ D*(width m:ℝ)^s

namespace Docket

def isPrime (d : ℕ) (hm : 5 ≤ m) : Code (Docket d m) Flag :=
  .seq (.seq .fst (graph d m)) (Bag.primality hm)

def marked (need : Bool) (hm : 5 ≤ m) (hd : 6 ≤ d) (q : PrimeSolver d m) (r : RawSolver d m) :
    Code (Docket d m) (Prediction m) :=
  .cond (isPrime d hm) (prime need hd q) (.seq .fst r)

def markedW (m w t : ℕ) := graphW m + Bag.primeW m + (1+(primeW m w + t))
def markedH (m d h : ℕ) (P Q : ℕ[X]) :=
  max (max h 12) (max (primeH m d h P) (Q.eval (h+d+m)))

theorem isPrime_ok (hi : Admissible g h z a C b) (hm : 5 ≤ m) :
    Tests g (isPrime d hm) (data z a C b)
      (Naji.Prime (Rank2.Prime.Edge (Rect.normal a C b))) (graphW m+Bag.primeW m) (max h 12) := by
  have hl := Peek.fst (A := DenseRaw d m) (B := Both (Face m) (Layout m)) g (normalized z a C b) (Surface.initial a C b,Surface.vector)
  have ht := (graph_ok hi.low).pull hl
  obtain ⟨v,hc,hv⟩ := Bag.primality_ok g hm (Bag.graph_of_linked hi.linked)
  exact ⟨v,ht.seq hc,hv⟩

structure Theory : Prop where
  reveal : Expose.Reveal
  preserve : Expose.Preserve
  generic : Expose.Generic

theorem marked_ok (ht : Theory) (hi : Admissible g h z a C b)
    (hm : 5 ≤ m) (hd : 6 ≤ d) (hn : NoCenter (Rect.normal a C b))
    (hq : PrimeCorrect need q w P) (hr : IrregularCorrect need r t Q)
    (hx : Marked (Rect.normal a C b)) :
    Yields g (marked need hm hd q r) (data z a C b) (RightAnswer need a C b)
      (markedW m w t) (markedH m d h P Q) := by
  unfold marked markedW markedH
  refine Yields.cond (isPrime_ok hi hm) ?_ ?_
  · exact fun hp => (prime_ok hi hd hp hn hq).weaken (Nat.le_add_right ..) (le_max_left ..)
  · intro hp
    have hv : ¬Vanishes a C b (Support.all m) 0 := fun he =>
      hp (Sack.prime ht.reveal ht.preserve ht.generic hm he hi.active hi.prime hi.linked hn hx)
    obtain ⟨v,hc,he⟩ := hr K g h z a C b hi hn hx hv
    have hl := Peek.fst (A := DenseRaw d m) (B := Both (Face m) (Layout m)) g (normalized z a C b) (Surface.initial a C b,Surface.vector)
    exact ⟨v,(hc.pull hl).weaken (Nat.le_add_left ..) (le_max_right ..),he⟩

def large (need : Bool) (hm : 5 ≤ m) (hd : 6 ≤ d) (q : PrimeSolver d m) (r : RawSolver d m) :
    RawSolver d m :=
  .seq (openF d m) (.cond (level d m) (scan hd ⟨0,by omega⟩) (marked need hm hd q r))

def largeW (m w t : ℕ) := Prepared.prepW m + (Prepared.checkLevelW m +
  (1+(scanW m + markedW m w t)))
def largeH (m d h : ℕ) (P Q : ℕ[X]) :=
  max h (max (Prepared.checkH h) (max (scanH h) (markedH m d h P Q)))

theorem large_ok (ht : Theory) (hm : 5 ≤ m) (hd : 6 ≤ d)
    (hq : PrimeCorrect need q w P) (hr : IrregularCorrect need r t Q)
    {L : ℕ[X]} (hh : ∀ h, largeH m d h P Q ≤ L.eval (h+d+m)) :
    ResidualCorrect need (large need hm hd q r) (largeW m w t) L := by
  intro K _ _ g h z a C b hi _ hn
  have hv := valid hi.low hi.bound hi.symbols
  refine Yields.weaken (h := largeH m d h P Q) ?_ le_rfl (hh h)
  unfold large largeW largeH
  refine Yields.seq (open_ok hi.low hi.bound) (Yields.cond (level_ok hv) ?_ ?_)
  · exact fun hl => (scan_ok hi _ hd hl).weaken (Nat.le_add_right ..) (le_max_left ..)
  · intro hl
    have hx : Marked (Rect.normal a C b) := by
      unfold Rect.Level at hl
      push Not at hl
      exact hl
    exact (marked_ok ht hi hm hd hn hq hr hx).weaken (Nat.le_add_left ..) (le_max_right ..)

end Docket
end Rank2.Internal.Cut
