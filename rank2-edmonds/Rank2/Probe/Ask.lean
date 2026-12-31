import Rank2.Probe.Run
/-! The two types of read-only query, with generic rows as well as
the individual axes of a component. -/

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

variable {b₀ : Index m K} {V : Line m → Line m → K}
def ask (s : Layout m q) (θ : T → Bool) (f : Square.Routine d q 1)
    (E : Finset T) : Flow (Input d m (Index m)) (fun _ : Option T => Input d m (Index m)) :=
  inspect s θ f (fun C => look s C E)

theorem ask_ok (hf : Square.Certified f₀ D₀ (1/2) P₀) (s : Layout m q)
    (θ : T → Bool) (hh : 2 ≤ h) (hz : Stage.Alphabet g h z) (hb : Small g h B)
    (hu : ∀ i, height g (u i) ≤ h) (ht : Fits P₀ d q h t)
    (hi : Indexed g t B V b₀) (E : Finset T) :
    Pays g (ask s θ f₀ E) ((z,B,u),b₀)
      (tells (W:=Input d m (Index m)) (Success B (chooseRow θ u) s.area V E)
        ((z,B,u),b₀) (price D₀ q+findW m q E.card)) (Keys.Tree.checkH t) :=
  inspect_ok hf s θ hh hz hb hu ht (fun _ hs hw => look_ok hs hi hw E)

variable [Fintype J]
def endTest (s : Layout m q) (θ : T → Bool) (f : Square.Routine d q 1)
    (J : Type) [Fintype J] [Online.Address J] :
    Flow (Input d m (Mat T J)) (fun _ : Option J => Input d m (Mat T J)) :=
  inspect s θ f (fun C => terminal s C J)

theorem end_ok [Online.Address J] (hf : Square.Certified f₀ D₀ (1/2) P₀) (s : Layout m q)
    (θ : T → Bool) (hh : 2 ≤ h) (hz : Stage.Alphabet g h z) (hb : Small g h B)
    (hu : ∀ i, height g (u i) ≤ h) (ht : Fits P₀ d q h t) (hd : Small g h D) :
    Pays g (endTest s θ f₀ J) ((z,B,u),D)
      (tells (W:=Input d m (Mat T J)) (Verdict B D (chooseRow θ u) s.area)
        ((z,B,u),D) (price D₀ q+(2*q*Fintype.card J*65:ℕ))) (Keys.Tree.checkH t) := by
  apply inspect_ok hf s θ hh hz hb hu ht
  intro H hs hw
  obtain ⟨o,ho,hp⟩ := terminal_ok hs hw (hd.mono ((le_max_left ..).trans ht))
  exact ⟨o,ho,hp.weaken le_rfl (by unfold endH Keys.Tree.checkH;omega)⟩

end Lens
end Rank2.Local
