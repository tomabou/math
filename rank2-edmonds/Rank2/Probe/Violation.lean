import Rank2.Probe.Point
import Rank2.Family.Ban

/-! A violation identified by the comparison index yields a numerical
violation. Crossings require only existence, collisions use the trial. -/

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

variable {W : Wire} {b₀ : W K} {p₀ : Line m → Code W Scalar} {kit : Reach.Tools d q}
  {G C : ℕ} {P₁ P₂ : ℕ[X]} {z₀ : Fin q → K}


open History
variable {o : Policy m} [Fintype J]

def via (s : Layout m q) (θ : T → Bool) (kit : Reach.Tools d q)
    (J : Type) [Fintype J] (j : J) : Code (Input d m (Mat T J)) (Point m) :=
  point s θ kit (fun i => .get .arg i j)

theorem via_core_ok (hk : Reach.Fits kit w G P₁ P₂) (s : Layout m q) (θ : T → Bool)
    (hh : 2 ≤ h) (hz : Stage.Alphabet g h z) (hb : Small g h B)
    (hu : ∀ i, height g (u i) ≤ h) (hd : Small g h D)
    (j : J) (hs : ¬ Clip B (replicateCol Unit (D.col j)) s.area (chooseRow θ u)) :
    ∃ x, Cost g (via s θ kit J j) ((z,B,u),D) x (basePointW m q w) (pointH P₁ P₂ d q G h) ∧
      Found B s.area (chooseRow θ u) (D.col j) z x :=
  point_core_ok hk s θ hh hz hb hu (W:=Mat T J) (b₀:=D) hd
    (fun i => (Cost.arg (A:=Mat T J) (g:=g) (h:=h) (x:=D) hd).cell i j) hs

theorem via_ok (hk : Reach.Fits kit w G P₁ P₂) (s : Layout m q) (θ : T → Bool)
    (hh : 2 ≤ h) (hz : Stage.Alphabet g h z) (hb : Small g h B)
    (hu : ∀ i, height g (u i) ≤ h) (hd : Small g h D)
    (j : J) (hs : ¬ Clip B (replicateCol Unit (D.col j)) s.area (chooseRow θ u)) :
    ∃ x, Cost g (via s θ kit J j) ((z,B,u),D) x (pointW m q w) (pointH P₁ P₂ d q G h) ∧
      Found B s.area (chooseRow θ u) (D.col j) z x :=
  point_ok hk s θ hh hz hb hu (W:=Mat T J) (b₀:=D) hd
    (fun i => (Cost.arg (A:=Mat T J) (g:=g) (h:=h) (x:=D) hd).cell i j) hs

theorem unstopped (hk : Reach.Fits kit w G P₁ P₂) (s : Layout m q)
    (hz : Function.Injective z) (hs : ¬ Stops B s.area a v) :
    ∃ x, Within s.area x ∧ regular B (scales x) ∧ trail B x a ⬝ᵥ v ≠ 0 := by
  let D' := B * replicateCol Unit v
  have he : replicateCol Unit (D'.col ()) = D' := by ext _ _; rfl
  have hv : ¬ Clip B (replicateCol Unit (D'.col ())) s.area
      (chooseRow (fun _ => true) a) := by rw [he,choose_all]; exact hs
  obtain ⟨x,_,hw,_,hr,hx⟩ := via_ok hk s _ (g:=none) (h:=2) le_rfl
    (z:=z) ⟨hz,fun _ => Nat.zero_le _⟩ (fun _ _ => Nat.zero_le _)
    (fun _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) () hv
  rw [he,choose_all] at hx
  refine ⟨x,hw,hr,fun ht => hx ?_⟩
  unfold D'
  rw [← Matrix.mul_assoc]; ext _ _
  exact ht

theorem cross (hk : Reach.Fits kit w G P₁ P₂) (s : Layout m q)
    (hz : Function.Injective z) (hs : ¬ Stops B s.area a (normal o c)) :
    ∃ x, Within s.area x ∧ regular B (scales x) ∧
      ¬ (o.ends.eqn c).Holds (trail B x a) := by
  obtain ⟨x,hw,hr,hx⟩ := unstopped hk s hz hs
  refine ⟨x,hw,hr,?_⟩
  simp only [dotProduct,normal,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,mul_one] at hx
  change ¬ trail B x a o.ends.l = c * trail B x a o.ends.r
  simpa [mul_comm,sub_eq_zero] using hx

omit [DecidableEq K] in
theorem by_single : Stops B S a (Pi.single e 1) ↔ Clip B (replicateCol Unit (B.col e)) S a := by
  have he : B * replicateCol Unit (Pi.single e (1:K)) = replicateCol Unit (B.col e) := by
    ext i j
    simp [Matrix.mul_apply,Pi.single_apply,mul_ite]
  rw [Stops,he]

omit [DecidableEq K] in
theorem Found.fires (hf : Found B S a (B.col e) z x) :
    Hits (trail B x a) e.1 := by
  refine ⟨e.2,fun he => hf.hit ?_⟩
  ext _ _
  exact he

omit [DecidableEq K] [Fintype J] in
theorem Found.raises (i : I) (j : J) (hf : Found B S (A.row i) (D.col j) z x) :
    A * res B (scales x) * D ≠ 0 := by
  intro he
  apply hf.hit
  ext _ _
  exact congrFun (congrFun he i) j

end Lens
end Rank2.Local
