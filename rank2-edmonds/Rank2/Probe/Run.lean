import Rank2.Probe.Measure
import Rank2.Probe.Look
import Rank2.Probe.Column

/-! Uniform interface to a small transpose station and its subsequent
read-only inspection. -/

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

namespace Lens
variable {s : Layout m q} {H : Flat q K} {u₀ v₀ : Line q → K} {g : Gauge K} {h h' : ℕ}
  {z : Fin d → K} {α β : Fin 2}

open Code Internal Forest
variable [DecidableEq K] {θ : Line m → Bool} {A₀ : Wire} {e₀ : A₀ K}
  {f₀ : Square.Routine d q 1} {P₀ : ℕ[X]} {D₀ ε : ℝ}
variable {W : Wire} {ω : W K} {L : Type} {t : ℕ}
  {f : Route q → Large.Flow (Both (Flat.Weights q) W) (Both (Flat.Weights q) W) L}
  {Q₀ : L → Prop}

abbrev Input (d m : ℕ) (W : Wire) := Both (Seed d m) W
abbrev Present (d m q : ℕ) (W : Wire) := Both (Input d m W) (Flat.Weights q)
def read (d m q : ℕ) (W : Wire) : Code (Present d m q W) (Both (Flat.Weights q) W) :=
  .pair .snd (.seq .fst .snd)

def inspect (s : Layout m q) (θ : T → Bool) (c : Square.Routine d q 1)
    (f : Route q → Large.Flow (Both (Flat.Weights q) W) (Both (Flat.Weights q) W) L) :
    Flow (Input d m W) (fun _ : L => Input d m W) :=
  (Flow.after .fst (measure s θ c)).retain.bind fun C =>
    takeFlow ((f C).withData (read d m q W) (fun _ => .seq .fst .fst))

def tells (Q : L → Prop) (x : W K) (r : ℝ) (i : L) (y : W K) (w : ℝ) :=
  y = x ∧ Q i ∧ w ≤ r

def Fits (P : ℕ[X]) (d q h t : ℕ) := max h (P.eval (h+d+q)) ≤ t

theorem inspect_ok (hf : Square.Certified f₀ D₀ (1/2) P₀) (s : Layout m q)
    (θ : T → Bool) (hh : 2 ≤ h) (hz : Stage.Alphabet g h z) (hb : Small g h B)
    (hu : ∀ i, height g (u i) ≤ h) (ht : Fits P₀ d q h t)
    (hw : ∀ H : Flat q K, Correct s B (chooseRow θ u) H → (∀ i, height g (H.wt i) ≤ t) →
      ∃ i, Q₀ i ∧ Large.Flow.Holds (f H.toRoute) (height g) (H.wt,ω) (H.wt,ω) i w
        (Keys.Tree.checkH t)) :
    Pays g (inspect s θ f₀ f) ((z,B,u),ω)
      (tells (W:=Input d m W) Q₀ ((z,B,u),ω) (price D₀ q+w)) (Keys.Tree.checkH t) := by
  let X : Input d m W K := ((z,B,u),ω)
  have hx : Meets ((.fst : Code (Input d m W) (Seed d m)).run (height g) X)
      (z,B,u) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  apply ((((measure_ok hf s θ hh hz hb hu).pre hx).retain).weaken
    (ht.trans (by unfold Keys.Tree.checkH;omega))).bind_same
  rintro C ⟨x,y⟩ r ⟨hx',hs,hv,hr⟩
  dsimp only at hx' hv
  subst x
  obtain ⟨i,hi,hf'⟩ := hw ⟨C,y⟩ hs (fun j => (hv j).trans ((le_max_right ..).trans ht))
  have hy : Meets ((read d m q W).run (height g) (X,y)) (y,ω) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hr' : Meets ((.seq .fst .fst : Code (Both (Present d m q W)
      (Both (Flat.Weights q) W)) (Input d m W)).run (height g) ((X,y),y,ω)) X 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hh' := (hf'.withData (g:=fun _ => .seq .fst .fst) hy hr').weaken
    (show 0+w+0 ≤ w by omega) (show max (max 0 (Keys.Tree.checkH t)) 0 ≤
      Keys.Tree.checkH t by omega)
  exact Pays.take hh' ⟨rfl,hi,add_le_add_left hr _⟩

end Lens
end Rank2.Local

