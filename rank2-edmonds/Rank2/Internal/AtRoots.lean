import Rank2.Internal.Classify

/-! End the routine directly at a prime graph or at a universal
vertex. The remaining case is the exposed prime bag. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Polynomial
open Rank2.Prime (Edge)

variable {K : Type} [Field K] [DecidableEq K] {m n d h w j H : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {P : ℕ[X]} {q : Pool d m}
    {o : Fin m} {D : Inspect (Focus d m) m} {v : Fin 3 → Fin m}

def missing (d m : ℕ) : Code (Docket d m) Flag :=
  .seq .fst (Frag.every fun i => Frag.opposite (wholeF d i))

def ordinary (d : ℕ) (hm : 5 ≤ m) : Code (Rooted d m) Flag :=
  .seq .fst (Frag.either (Frag.opposite (missing d m)) (Docket.isPrime d hm))

def ordinaryW (m : ℕ) :=
  m*(m*13+1+2+2)+1+2+(Docket.graphW m+Bag.primeW m+2)

theorem ordinary_ok (hi : Admissible g h z a C b) (hm : 5 ≤ m) (v : Fin 3 → Fin m) :
    Tests g (ordinary d hm) (Docket.data z a C b,v)
      (¬NoCenter (Rect.normal a C b) ∨ Naji.Prime (Edge (Rect.normal a C b)))
      (ordinaryW m) (max h 12) := by
  have hl := Peek.fst (A := DenseRaw d m) (B := Both (Face m) (Layout m))
    g (normalized z a C b) (Surface.initial a C b,Surface.vector)
  have hm' : Tests g (missing d m) (Docket.data z a C b)
      (NoCenter (Rect.normal a C b)) (m*(m*13+1+2+2)+1) h := by
    obtain ⟨y,hc,e⟩ := Tests.every fun k => (hi.whole_ok k).opposite
    rw [Fintype.card_fin] at hc
    exact ⟨_,hc.pull hl,e⟩
  have ht := hm'.opposite.either (Docket.isPrime_ok hi hm)
  obtain ⟨y,hc,e⟩ := ht
  exact ⟨_,(hc.pull (Peek.fst (B := Leads m) g (Docket.data z a C b) v)).weaken le_rfl (by omega),e⟩

def atRoots (hm : 5 ≤ m) (hd : 6 ≤ d) (o : Fin m) (q : Pool d m)
    (D : Inspect (Focus d m) m) : Inspect (Rooted d m) m :=
  .cond (ordinary d hm)
    (.seq (.seq (.seq .fst .fst) .fst) (q m le_rfl)) (attack hd o q D)

def atRootsW (m w j : ℕ) := ordinaryW m + (1+(w+attackW m w j))
def atRootsH (P : ℕ[X]) (m h d H : ℕ) :=
  max (max h 12) (max (P.eval (h+d+m)) (attackH P m h d H))

theorem atRoots_ok (hi : Admissible g h z a C b) (hm : 5 ≤ m) (hd : 6 ≤ d) (ho : o.val = 0)
    (he : Expose.Reveal) (hq : Library q w P) (hD : Focused g D z a C b j H)
    (hv : Ready a C b v) :
    Yields g (atRoots hm hd o q D) (Docket.data z a C b,v) (RightAnswer true a C b)
      (atRootsW m w j) (atRootsH P m h d H) := by
  unfold atRoots atRootsW atRootsH
  refine Yields.cond (ordinary_ok hi hm v) ?_ ?_
  · intro h
    have hp : Principal a C b :=
      ⟨hv.pairwise,hv.active,hv.prime,hv.linked,fun hn => h.resolve_left (not_not.mpr hn)⟩
    obtain ⟨y,hc,e⟩ := hq m le_rfl hm K g _ z a C b hi.alphabet hi.bound
      hi.low.1.2.1 hi.low.1.2.2.1 hi.low.1.2.2.2 hp
    have hl := Peek.fst (A := Docket d m) (B := Leads m) g (Docket.data z a C b) v
    exact ⟨y,(hc.pull hl.left.left).weaken (Nat.le_add_right ..) (le_max_left ..),e⟩
  intro h
  have hn := not_or.mp h
  have hr := hv.result.resolve_left (fun e => hn.1 (fun h => h e.choose e.choose_spec))
  exact (attack_ok (setup hi) hd ho he hq hD hi.prime hi.linked hn.2 hr).finish.weaken
    (Nat.le_add_left ..) (le_max_right ..)

end Rank2.Internal.Sack
