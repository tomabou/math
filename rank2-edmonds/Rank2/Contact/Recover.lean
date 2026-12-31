import Rank2.Internal.HitPrepare
import Rank2.Contact.Trail

/-! Recover a regular direction only in the case where a collision
actually needs it. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

namespace Round
open Code Internal
variable {z : Fin d → K} {D₂ : Forest.EntryTable m 2 K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y : Lens.Banks m K}
  {E E' : Finset (Line m)} {f f' : Jobs m}

variable {a₀ : Gear d m k} {ρ : Rates} {C₀ : Cover m} 

variable [DecidableEq K] {t t' : Trail m} {c₁ c₂ : Cause m}


def letters (d m : ℕ) : Code (State d m) (Point d) := .seq .fst (.seq .fst .fst)
def core (d m : ℕ) : Code (State d m) (Mat (Line m) (Line m)) := .seq .fst (.seq .fst (.seq .snd .fst))
def terminal (d m : ℕ) : Code (State d m) (Mat (Line m) (Fin 2)) := .seq .fst (.seq .fst (.seq .snd .snd))
def weights (d m : ℕ) : Code (State d m) (Flat.Weights m) := .seq .fst (.seq .snd (.seq .fst .fst))
def raw (d m : ℕ) : Code (State d m) (Flat.Weights m) := .seq .fst (.seq .snd (.seq .fst .snd))
def dict (d m : ℕ) : Code (State d m) (Keys.Dict (2*m)) := .seq .fst (.seq .snd .snd)
def readSeed (d m : ℕ) : Code (State d m) (Lens.Seed d m) :=
  .pair (letters d m) (.pair (core d m) (weights d m))

def recover (a : Gear d m k) (C : Route m) (i j : Fin m) (c : Cause m) :
    Code (State d m) (Point m) :=
  (staged (k^2) c.before C (i,c.axis)).route fun p =>
    .seq (.pair (readSeed d m) (core d m))
      (Lens.via p.1 p.2 a.solve T (j,c.side))

theorem recover_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (hv : c₁.Valid B l.flat k i j) (R : Fin (2*m) → Fin (2*m) → Fin (2*m))
    (Y : Lens.Banks m K) :
    ∃ x, Meets ((recover a₀ l.flat.toRoute i j c₁).run (height g) (state z B D₂ l R Y))
             x (Lens.pointW m (k^2) ρ.small) ρ.peak ∧
      Sweep.Ready g ρ.h B x l.flat.wt ∧
      Sweep.Strike B x (l.flat.axis (i,c₁.axis)) k c₁.before j := by
  obtain ⟨G,P,Q,hk,ht⟩ := hc.solve
  have hu : ¬ Clip B (replicateCol Unit (B.col (j,c₁.side))) (pad (k^2) c₁.before).area
      (Lens.chooseRow (Lens.rule l.flat.toRoute (i,c₁.axis)) l.flat.wt) := by
    rw [Lens.rule_eq,area_pad hv.size,←Lens.by_single]
    exact hv.hit
  obtain ⟨x,hw,hx⟩ := Lens.via_core_ok hk _ _ hs.two hs.alphabet hs.core hs.wt hs.core _ hu
  rw [Lens.rule_eq,area_pad hv.size] at hx
  have he : Meets ((Code.pair (readSeed d m) (core d m)).run (height g) (state z B D₂ l R Y))
      ((z,B,l.flat.wt),B) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hp := staged_ok g (W:=State d m) (state z B D₂ l R Y)
    hv.size l.flat.toRoute (i,c₁.axis)
  have hw' := hw.run
  rw [← Lens.Mask.via_eq] at hw'
  refine ⟨x,(hp.route (f:=fun p => .seq (.pair (readSeed d m) (core d m))
      (Lens.via p.1 p.2 a₀.solve T (j,c₁.side)))
    (seq_meets he hw')).weaken (by unfold Lens.pointW;omega) (by omega),
    ⟨hs.two,hs.core,?_,hs.wt⟩,hx.within,hv.size,hx.reg,hx.fires⟩
  intro i
  rcases hx.small i with h|⟨r,hr⟩
  · rw [h];exact (height_zero _).trans hs.two
  rw [←hr];exact hs.alphabet.2 r

end Round
end Rank2.Local
