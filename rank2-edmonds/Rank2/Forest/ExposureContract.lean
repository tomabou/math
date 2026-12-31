import Rank2.Internal.StarContract

/-! The two-coordinate recovery lemma, stability of proper cuts,
and the purely algebraic consequence at a generic center. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {P : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


def moved (a : Left m K) (C : Mid m K) (b : Right m K) (S : Mid m K) :=
  hit (moveL C S a) (advance C S) (moveR C S b)

def Minor (a : Left m K) (C : Mid m K) (b : Right m K)
    (x r u t k l : Fin m) : Prop :=
  ∃ (L : Type) (_ : Field L) (f : K →+* L) (v w : L) (S : Mid m L),
    Resolves (C.map f) (scales (spike l v + spike k w)) S ∧
    let H := moved (a.map f) (C.map f) (b.map f) S
    H u t * H x r ≠ H u r * H x t

def Reveal : Prop :=
  ∀ {m : ℕ} {K : Type} [Field K]
    {x r u t k l : Fin m} {P : Support m} {a : Left m K} {b : Right m K} {C : Mid m K},
    Local a C b (Support.all m) → Active a b (Support.all m) → Vanishes a C b P 0 →
    P x = true → P r = true → P u = true → P t = true → P k = true → P l = true →
    let W := Rect.normal a C b
    W x r 1 0 ≠ 0 → W k u 1 0 ≠ 0 → W t l 1 0 ≠ 0 → W t k 1 0 = 0 →
    ¬FitsCells W x r u t → FitsCells W x r k t → FitsCells W x r u l →
    FitsCells W x r k l → Minor a C b x r u t k l

def Preserve : Prop :=
  ∀ {m : ℕ} {K L : Type} [Field K] [Field L]
    {k : Fin m} {z : L} {a : Left m K} {b : Right m K} {C : Mid m K}
    {S : Mid m L} (f : K →+* L)
    (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m)),
    Atomic (system hl ha) Set.univ → Linked (system hl ha) Set.univ →
    Resolves (C.map f) (scales (spike k z)) S → a.map f*S*b.map f = 0 →
    ∀ (hl' : Local (moveL (C.map f) S (a.map f)) (advance (C.map f) S)
          (moveR (C.map f) S (b.map f)) (Support.all m))
      (ha' : Active (moveL (C.map f) S (a.map f)) (moveR (C.map f) S (b.map f)) (Support.all m)),
      (∀ i j, hit a C b i j ≠ 0 → moved (a.map f) (C.map f) (b.map f) S i j ≠ 0) →
      Atomic (system hl' ha') Set.univ

def Frozen (a : Left m K) (C : Mid m K) (b : Right m K) :=
  ∀ {L : Type} [Field L] (f : K →+* L) (z : Fin m → L) {S : Mid m L} {F G : Frames m L},
    Resolves (C.map f) (scales z) S →
    Framed (moveL (C.map f) S (a.map f)) (moveR (C.map f) S (b.map f)) (Support.all m) F G →
    ∀ i j, Rect.normal a C b i j 1 0 = 0 →
      cells F (advance (C.map f) S) G i j 1 0 = 0 ∧
      (defect (Rect.normal a C b) i j = 0 → defect (cells F (advance (C.map f) S) G) i j = 0)

def StarOrRoots (W : Cells m K) :=
  (∃ k, Whole W k ∧ ∀ i j, i ≠ k → j ≠ k → W i j 1 0 = 0) ∨
    ∃ x y r, Roots W x y r

def Generic : Prop :=
  ∀ {m : ℕ} {K : Type} [Field K]
    {a : Left m K} {b : Right m K} {C : Mid m K},
    5 ≤ m → Vanishes a C b (Support.all m) 0 →
    ∀ (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m)),
    Atomic (system hl ha) Set.univ → Linked (system hl ha) Set.univ →
    Marked (Rect.normal a C b) → Frozen a C b → StarOrRoots (Rect.normal a C b)

end Rank2.Expose

