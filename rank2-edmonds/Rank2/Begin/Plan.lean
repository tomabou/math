import Rank2.Cycle.Start
import Rank2.Index.Right

/-! Resources for the entire local improvement algorithm. The execution
does not receive its own bounds as input. -/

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

open Code Forest Internal
variable {z : Fin d → K} {D₂ : EntryTable m 2 K} {f : Jobs m} {r₀ : ℝ}
  {s s' : Shelf m k} {w₁ : Wish m}

namespace Improve
variable {A₀ : Matrix (Fin n) (Line m) K} {D₀ : Matrix (Line m) (Fin p) K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y Y' : Lens.Banks m K}
  {V V' : Shelf.Cache k (7*m) K} {j₁ j₂ : ℕ} {w₀ w₁ w₂ : ℝ}


structure Gear (d m k : ℕ) where
  cycle : Cycle.Gear d m k
  alphabet : 2*m ≤ d
  read : Square.Routine d (slots k) 1
  solve : Reach.Tools d (slots k)

structure Rates where
  cycle : Cycle.Rates
  amount : ℝ
  small : ℕ
  t : ℕ
  peak : ℕ

structure Licensed (a : Gear d m k) (h : ℕ) (r : Rates) : Prop where
  two : 2 ≤ h
  cycle : Cycle.Licensed a.cycle r.cycle
  budget : r.cycle.peak ≤ r.peak
  right : ∃ P, Fast.LabelsOK a.cycle.pass.label r.cycle.pass.sort P ∧
    Keys.bump P (2*m) h ≤ r.cycle.input
  read : ∃ P, Square.Certified a.read r.amount (1/2) P ∧ Lens.Fits P d (slots k) h r.t
  solve : ∃ G P Q, Reach.Fits a.solve r.small G P Q ∧
    Verify.concludeH P Q d (slots k) G h r.t ≤ r.peak

variable {a₀ : Gear d m k} {ρ : Rates}

theorem Licensed.le (hc : Licensed a₀ h ρ) : h ≤ ρ.cycle.input := by
  obtain ⟨P,_,hp⟩ := hc.right
  unfold Keys.bump at hp
  omega

theorem Licensed.input (hc : Licensed a₀ h ρ) : ρ.cycle.input ≤ ρ.cycle.pass.t :=
  hc.cycle.le.trans (hc.cycle.upper.trans hc.cycle.pass.lower)

theorem Licensed.peak (hc : Licensed a₀ h ρ) : ρ.cycle.pass.t ≤ ρ.cycle.peak := by
  have hu := hc.cycle.query
  have hs := hc.cycle.pass.scan
  unfold Keys.Tree.checkH at hs
  omega

def initPage (m : ℕ) : Cover m := ⟨⟨id,univ⟩,fun _ => none⟩
def writeFile (W : Wire) (m : ℕ) : Code W (File m) :=
  .pair (.tab fun _ => .lit true) (.tab fun _ => .lit false)

theorem writeFile_ok {W : Wire} [DecidableEq K] (g : Gauge K) (x : W K) (m : ℕ) :
    Meets ((writeFile W m).run (height g) x) (Cycle.empty m K).file (12*m) 2 := by
  have h₁ : ∀ _ : Line m, Meets ((.lit true : Code W _).run (height g) x) 1 1 2 :=
    fun _ => (Cost.lit g x true).run
  have h₂ : ∀ _ : Line m, Meets ((.lit false : Code W _).run (height g) x) 0 1 2 :=
    fun _ => (Cost.lit g x false).run
  exact (pair_meets (Code.tab_meets (p:=fun _ : Line m => .lit true) (v:=fun _ => 1) h₁)
     (Code.tab_meets (p:=fun _ : Line m => .lit false) (v:=fun _ => 0) h₂)).weaken
        (by simp [Line];omega) le_rfl

end Improve
end Rank2.Local

