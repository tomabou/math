import Rank2.Reduce.Peak

/-! All the numerical processing of the saved forest is included.
The only remaining subroutine is the stationary search itself. -/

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

open Forest Internal Code Elim
namespace Square
variable {h t r G N b₀ : ℕ} {g : Gauge K} [DecidableEq K]
    {Y Y' : Memory m p} {H L : ℕ[X]} {R R' : EntryTable m p K}
    {u₀ u' : Probe p K} {C' : Mid m K} {z : Fin d → K}
variable {f : Frame m p} {a : Fast.Labels d (2*m)} {j : Station.Project m p}
  {l uW : ℕ} {P₀ : ℕ[X]} {A₀ A₁ : Wire}
variable {j₀ : Memory m p → Station.Project m p} {k₀ : Next m p A₀ A₁}
  {e₀ : A₀ K} {Q₀ : A₁ K → Prop} {F₀ : Flat m K} {v₀ h₀ : ℕ}
  {D₀ D₁ ε : ℝ} {E : ℕ[X]}

theorem total_bill {c : ℕ} (hε : 0 < ε)
    (hD₁ : 0 < D₁)
    (hw : (w:ℝ) ≤ D₀ * (width m:ℝ)^(9/4+ε))
    (ht : (t:ℝ) ≤ D₁ * (width (2*m):ℝ)^(1+ε)) :
    (bill m w t (c*width m^2):ℝ) ≤
      (46*D₀ + (c:ℝ) + 1000 + 4*D₁*(2:ℝ)^(1+ε))*(width m:ℝ)^(9/4+ε) := by
  have hm : 0 < width m := by unfold width; omega
  have h₂ := Elim.square_le hm (show (2:ℝ) ≤ 9/4+ε by linarith)
  have hx := label_bill hD₁ hε ht
  apply le_trans (Nat.cast_le.mpr (basic_bill m w t (c*width m^2)) :
    (bill m w t (c*width m^2):ℝ) ≤ _)
  push_cast
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) c)]

theorem speed (hε : 0 < ε) (hs : Station.Speed ε) : Speed ε := by
  obtain ⟨n,D,PE,hd,hs⟩ := hs
  obtain ⟨G,U,hu,hf⟩ := frames (by linarith : 2 < 9/4+ε) (MM.square hε)
  obtain ⟨k,V,PH,hv,hl⟩ := Fast.labels hε
  obtain ⟨c,PL,hj⟩ := Station.projectionSpeed
  obtain ⟨P,hP⟩ := height_bound PE PL PH G
  let W := 46*U + (c:ℝ) + 1000 + 4*V*(2:ℝ)^(1+ε)
  have hW : 0 < W := by unfold W; positivity
  refine ⟨n+k,D+W,P,by positivity,?_⟩
  intro d m p hL hp A B Y f
  rw [Nat.add_mul] at hL
  have hk : k ≤ d := (Nat.le_mul_of_pos_right k
      (Nat.pow_pos (show 0 < width m by unfold width;omega) (n:=2))).trans (by omega)
  obtain ⟨a,w,ha,hw⟩ := hf m p hp
  obtain ⟨b,t,hb,ht⟩ := hl d (2*m) hk
  choose j hj using hj m p hp
  obtain ⟨q,hq⟩ := hs d m p (by omega) hp _ _ Y (receive a b j f)
  exact ⟨_,ha.session hb hj hq hd hW (total_bill hε hv hw ht) (fun h => hP _ _ _ h hp)⟩
end Square
end Rank2.Local
