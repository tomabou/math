import Rank2.Forest.Offer

/-! Align two endpoints on one support. The two families of tests
may use different frozen constants, and the input centers may also
differ away from the aligned coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Palette Component Run Code
open Secant (pairH pairW)

variable {A D : Wire} {m d n s h w u : ℕ} {K J T U : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {E : Engine d m J} {L : Capacity} {a : A K}
    {P : Palette m J T K} {Q : Palette m J U K}
    {x y : Fin m → K} {z : Fin d → K} {Z : Code A (Point d)}
    {q : Desk A m J T s} {r : Desk A m J U s} {σ : Fin s ↪ Fin m}
    {l : List (Test (Key m J T))} {k : List (Test (Key m J U))}

structure Alphabet (g : Gauge K) (L : Capacity) (Z : Code A (Point d)) (a : A K)
    (z : Fin d → K) : Prop where
  direct : Meets (Z.run (height g) a) z 0 0
  grid : Stage.Alphabet g L.alpha z

theorem Alphabet.pull (ha : Alphabet g L Z a z) {p : Code D A} {b : D K}
    (hp : Meets (p.run (height g) b) a 0 0) : Alphabet g L (p.seq Z) b z :=
  ⟨seq_meets hp ha.direct,ha.grid⟩

theorem Alphabet.before (ha : Alphabet g L Z a z) (b : D K) :
    Alphabet g L (.seq .fst Z) (a,b) z := ha.pull ⟨rfl,le_rfl,le_rfl⟩

theorem Alphabet.cost (ha : Alphabet g L Z a z) (hh : L.alpha ≤ h) :
    Cost g Z a z 0 h :=
  ⟨ha.direct.weaken le_rfl (Nat.zero_le _),fun i => (ha.grid.2 i).trans hh⟩

def Desk.align (E : Engine d m J) (Z : Code A (Point d)) (u : ℕ) (σ : Fin s ↪ Fin m)
    (q : Desk A m J T s) (l : List (Test (Key m J T)))
    (r : Desk A m J U s) (k : List (Test (Key m J U))) :=
  combine Z (E.merge s u) (q.access σ) l (r.access σ) k

def Suited (g : Gauge K) (L : Capacity) (q : Desk A m J T s) (a : A K)
    (P : Palette m J T K) (x : Fin m → K) (σ : Fin s ↪ Fin m) :=
  Open g q a P x σ (pairW L.limit) L.height L.chartH

theorem Loaded.suited (hq : Loaded g L n q a P x σ) : Suited g L q a P x σ :=
  hq.opened.weaken (by unfold pairW; omega) le_rfl
    (by unfold Capacity.chartH pairH; omega)

theorem Suited.tint {v : ℕ} {r : Desk A m J U s} (c : J) (hp : Loaded g L n q a P x σ)
    (hq : Loaded g L v r a Q y σ) :
    Suited g L (Secant.tint c q r) a (Secant.against c P Q) y σ :=
  Secant.tint_open c hp.opened hq.opened

variable [Fintype J]

theorem Suited.ready (hq : Suited g L q a P x σ) (hr : Rated E L) :
    Ready g (q.access σ) a (P.openAt x σ) (pairW L.limit) L.chartH := by
  have he := Open.ready hq (by have := hr.positive; omega)
  rwa [max_eq_right ((le_max_left _ _).trans hr.ready_height)] at he

theorem Suited.align (hq : Suited g L q a P x σ) (hr : Suited g L r a Q y σ)
    (hE : Rated E L) (hz : Alphabet g L Z a z)
    (hs : s ≤ L.size) (hu : s ≤ u) (hw : u ≤ L.length)
    (hl : weight l ≤ u) (hk : weight k ≤ u) (h₁ : Clear P.read l) (h₂ : Clear Q.read k) :
    Runs g (Desk.align E Z u σ q l r k) a
      (Outcome z (P.openAt x σ) l (Q.openAt y σ) k) (L.tax u) L.peak := by
  obtain ⟨t,p,hp,hw',hh⟩ := hE.pair s u hs hu hw
  have h := combine_runs hp hz.direct hz.grid hE.atLeast hu
    (hq.ready hE) (hr.ready hE) hl hk h₁ h₂
  rw [Nat.zero_add,Nat.zero_add] at h
  exact h.weaken hw' hh

end Rank2.Forest.Circuit
