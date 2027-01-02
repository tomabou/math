import NR15.Flag.JournalPast

/-! A scalar invariant separates delayed ordinary updates from the
exact values available at exceptional reads. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}
variable {H K Y : Grid F} {v : Answers F}

def liveNow (x : Book F) (e : Bool) (q i : ℕ) := live x i (visit (depth x) e q)
def Ready (x : Book F) (e : Bool) (q : ℕ) (H G : Grid F) :=
  ∀ l < (probes x).1, ∀ i,
    let j := (probes x).2 l
    G j i + (∑ a ∈ range q, direct x e a i j) = H j i + ∑ a ∈ range q, extra x e a i j

def Matching (x : Book F) (e : Bool) (q : ℕ) (H G : Grid F) :=
  ∀ l < (probes x).1, ∀ i, ¬ liveNow x e q i →
    G ((probes x).2 l) i = H ((probes x).2 l) i

def Follows (x : Book F) (e : Bool) (q : ℕ) (H K : Grid F) :=
  ∀ l < (probes x).1, ∀ i, liveNow x e q i →
    let j := (probes x).2 l
    H j i + direct x e q i j = K j i

def Writes (x : Book F) (e : Bool) (q : ℕ) (K G Y : Grid F) :=
  ∀ l < (probes x).1, ∀ i,
    let j := (probes x).2 l
    Y j i = if liveNow x e q i then G j i else K j i

theorem Ready.start (x : Book F) (e : Bool) (H : Grid F) : Ready x e 0 H H := by
  intro l h i
  simp

theorem Ready.agree (a : Ready x e q H G) (d : q ≤ depth x) (b : j < (probes x).1)
    (f : Safe (live x i) (depth x) e q) :
    G ((probes x).2 j) i = H ((probes x).2 j) i := by
  have h := a j b i
  dsimp only at h
  rw [aligned d f] at h
  exact add_right_cancel h

theorem Ready.matching (a : Ready x e q H G) (d : q ≤ depth x) : Matching x e q H G :=
  fun _ b _ p => a.agree d b (Or.inr p)

theorem Ready.done (a : Ready x e (depth x) H G) (b : j < (probes x).1) :
    G ((probes x).2 j) = H ((probes x).2 j) :=
  funext fun _ => a.agree le_rfl b (Or.inl rfl)

theorem Ready.advance (a : Ready x e q H G) (u : q < depth x)
    (z : Permit x n r c mass) (h : Present x v e (q+1))
    (b : Follows x e q H K) (p : Writes x e q K G Y) :
    Ready x e (q+1) K (turn ((fill x v,e,q),Y)) := by
  intro l g i
  have t := a l g i
  have y := p l g i
  dsimp only at t y ⊢
  change turn ((fill x v,e,q),Y) ((probes (fill x v)).2 l) i + _ = _
  rw [exit (z.filled v) g,show probes (fill x v) = probes x from rfl,known h u g]
  change Y ((probes x).2 l) i + extra x e q i ((probes x).2 l) + _ = _
  rw [sum_range_succ,sum_range_succ,y]
  split
  next d =>
    have w := b l g i d
    dsimp only at w
    rw [← w]
    linear_combination t
  next d =>
    have m := a.matching u.le _ g i d
    rw [m] at t
    have w := add_left_cancel t
    rw [w,show direct x e q i ((probes x).2 l) = 0 from ite_eq_right d]
    abel

end NR15.Flag.Journal
