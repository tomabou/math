import Rank2.Forest.Principal
import Rank2.Forest.ScreenCode

/-! Positive and exhausted certificates from the ordered scan. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Circuit Component Screening Code Run Polynomial
open scoped Classical

variable {A : Wire} {H K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {a : A K} {m p d w c h : ℕ} {cost : ℕ → ℕ} {C : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x : Fin m → K} {z : Fin d → K}
    {q : Depot A m (Channel p) Unit} {Z : Code A (Point d)}
    {r : Catalogue d m} {D ε : ℝ} {P : ℕ[X]} {F : Atlas m H}
    {U : Finset H} {single : Bool} {b : Right m K}

def size (F : Atlas m H) (i : H) := count (F.set i)

def label (F : Atlas m H) (C : Mid m K) (b : Right m K) (i : H) :=
  SafeFail (F.tree i) C b

def poll (single : Bool) (w : ℕ) (cost : ℕ → ℕ) (Z : Code A (Point d))
    (q : Depot A m (Channel p) Unit) (r : Catalogue d m) (F : Atlas m H) (U : Finset H) :=
  screen single (fun i => flag w cost Z q r (F.tree i)) U (size F)

def bills (F : Atlas m H) (D ε : ℝ) (w : ℕ) (cost : ℕ → ℕ) (i : H) :=
  expense D ε w cost (size F i)

theorem polled (hr : Uniform r D ε P) (hq : Delayed g q a (Board.place C R v u) x w h cost)
    (hz : Meets (Z.run (height g) a) z 0 0) (hg : Stage.Alphabet g c z)
    (hs : ∀ i ∈ U, Bridge.Safe (F.tree i) C (R*v)) :
    Flows g (poll single w cost Z q r F U) a
      (Answer single (size F) (bills F D ε w cost) (label F C (R*v)) U a)
      (P.eval (c+h+d+m)) :=
  screened fun i hi => flag_ok hr hq hz hg (hs _ hi)

variable {y : Reply H}

omit [DecidableEq K] in
theorem found (hy : Correct single (size F) (label F C b) U y) (i : H) (hi : i ∈ y.chosen) :
    ¬Vanishes ((F.tree i).predicted C b) C b (F.set i) 0 := by
  rcases hy.pos i hi with ⟨he,_⟩|⟨_,he⟩
  · contradiction
  · exact he

omit [DecidableEq K] in
theorem absent (hy : Correct single (size F) (label F C b) U y)
    (ha : single = false ∨ y.chosen = ∅)
    (i : H) (hi : i ∈ U) (hn : i ∉ y.chosen) (t : Fin m → K) :
    Vanishes ((F.tree i).predicted C b) C b (F.set i) t := by
  rcases hy.neg i (by rwa [hy.all ha]) hn with ⟨_,he⟩|⟨he,_⟩
  · exact he t
  · contradiction

end Rank2.Forest.Inner
