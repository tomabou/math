import Rank2.Forest.Actual
import Rank2.Forest.Depot

/-! A right-strip read gives constant-time observations for both
sites of every test covered by that strip. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.StripTest
open Internal Circuit Palette Bundle Component Micro
open scoped Classical

variable {m p s h : ℕ} {K : Type} [Field K] {A : Wire}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {P : Board m p K} {g : Gauge K} {x : A K} {e : StripTest m p}
    {q : Bank A (Line s) (East m (Channel p))}
    {c d : Channel p} {σ : Fin s → Fin m} {f : Fin 2 → Fin s}

def window (P : Board m p K) (τ : Fin 2 → Fin m) : Board 2 p K :=
  ⟨subB τ P.C,P.R.submatrix (atLine τ) id,P.fixed⟩

def code (e : StripTest m p) : StripTest 2 p := ⟨0,1,e.c,e.d,e.mode⟩

theorem window_place (C : Mid m K) (R : EntryTable m p K) (v u : Probe p K)
    (τ : Fin 2 → Fin m) :
    window (Board.place C R v u) τ =
      Board.place (subB τ C) (R.submatrix (atLine τ) id) v u := by
  have hr : ((Board.place C R v u).R.submatrix (atLine τ) id) =
      (Board.place (subB τ C) (R.submatrix (atLine τ) id) v u).R := by
    ext i (j|(_|_)) <;> rfl
  rw [window,hr]
  rfl

theorem window_holds :
    e.code.Holds (window P (axes e.i e.j)) c d ↔ e.Holds P c d := by
  unfold Holds code
  cases e.mode
  · simp only [outward_a]
    rfl
  · simp only [outward_b]
    rfl

def access (q : Bank A (Line s) (East m (Channel p))) (σ : Fin s → Fin m)
    (f : Fin 2 → Fin s) : Reader A (Key 2 (Channel p) Unit)
  | .core i j => q (atLine f i) (.inl (atLine (σ ∘ f) j))
  | .terminal i k => q (atLine f i) (.inr k)
  | .frozen _ => .lit false

variable [DecidableEq K]

theorem access_ok (hq : Delivers g q x ((Board.place C R v u).rightStrip σ) 4 h)
    (f : Fin 2 → Fin s) (hh : 2 ≤ h) :
    Supplies g (access q σ f) x (window (Board.place C R v u) (σ ∘ f)).read 4 h := by
  rintro (⟨i,j⟩|⟨i,c⟩|_)
  · exact hq _ _
  · exact hq _ _
  · exact (Gives.zero _ _).weaken (by decide) hh

theorem local_ok (hq : Delivers g q x ((Board.place C R v u).rightStrip σ) 4 h)
    (he : e.Valid (Board.place C R v u)) (hσ : σ ∘ f = axes e.i e.j) (hh : 2 ≤ h) :
    Selects g (e.code.select (access q σ f)) x (e.Actual (Board.place C R v u))
      (cost p 4) (testH h) := by
  have hv := access_ok hq f hh
  rw [hσ,window_place] at hv
  have he' := (window_holds (e := e) (c := e.c) (d := e.d)).mpr he
  rw [window_place] at he'
  have ht := selected hv (s := e.code) he'
  refine ht.change ?_
  intro i hi
  apply (window_holds (e := e)).mp
  rw [window_place]
  exact hi

end Rank2.Forest.StripTest
