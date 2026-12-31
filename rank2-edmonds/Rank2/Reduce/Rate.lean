import Rank2.Reduce.Session
import Rank2.Fast.LabelBound

/-! Both matrix multiplications and the pivot computation fit the
same square budget. Scalar labeling is charged once per column. -/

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

theorem wider {I J : Type} [Fintype I] [Fintype J] {c : Elim.Solve I J}
    (hc : Elim.Gauss c t n h) (ht : t ≤ w) (hh : h ≤ r) :
    Elim.Gauss c w n r := by
  intro K _ _ g b A ha
  obtain ⟨i,R,hq,hp⟩ := hc K g b A ha
  refine ⟨_,_,hq.weaken ht ?_,hp⟩
  unfold limit peakBound mergeBound liftBound sBound zBound prodH vol
  gcongr

theorem frames (he : (2:ℝ) < ε) (hm : MM.Speed 1 1 1 ε) :
    ∃ (G : ℕ) (D : ℝ), 0 < D ∧ ∀ m p : ℕ, p ≤ dim m →
      ∃ (f : Frame m p) (w : ℕ), Safe f w G ∧ (w:ℝ) ≤ D*(width m:ℝ)^ε := by
  obtain ⟨C,u,hc,hu⟩ := Elim.table hm
  obtain ⟨A,V,hv,hv'⟩ := Elim.speed_of_square he hm
  refine ⟨C+A, (13+(C:ℝ)+V)*(4:ℝ)^ε, by positivity,?_⟩
  intro m p hp
  have h₀ := size_pos m
  have h₁ := size_line m
  obtain ⟨s,hs⟩ := hc _ h₀ _ _ _ h₁ h₁ h₁
  obtain ⟨r,hr⟩ := hc _ h₀ _ _ _ h₁
    (show Fintype.card (Fin p) ≤ dim m from (Fintype.card_fin _).trans_le hp) h₁
  obtain ⟨e,t,he',ht⟩ := hv' _ h₀ _ _ h₁ h₁
  let w := 13*(dim m*dim m)+u (dim m)+t
  have hw : u (dim m) ≤ w := by unfold w; omega
  have hc' := Nat.mul_le_mul_right (dim m) (Nat.le_add_right C A)
  have ha' := Nat.mul_le_mul_right (4*dim m) (Nat.le_add_left A C)
  refine ⟨⟨⟨s,e⟩,r⟩,w,⟨⟨by unfold w;omega,hs.weaken hw hc',
    wider he' (Nat.le_add_left ..) ha'⟩,hp,hr.weaken hw hc'⟩,?_⟩
  have hu' := hu (dim m)
  have h₂ := Elim.square_le h₀ he.le
  unfold w
  push_cast
  rw [mul_assoc (13+(C:ℝ)+V),← Real.mul_rpow (by norm_num) (by positivity)]
  have hd : (4:ℝ)*width m = dim m := by unfold dim; push_cast; rfl
  rw [hd]
  linarith

theorem basic_bill (m w t l : ℕ) :
    bill m w t l ≤ 46*w+l+1000*(width m*width m)+4*width m*t := by
  unfold bill endW Keys.fee Keys.classCost matCost width
  ring_nf
  omega

theorem label_bill {V : ℝ} (hv : 0 < V) (hε : (0:ℝ) < ε)
    (ht : (t:ℝ) ≤ V * (width (2*m):ℝ)^(1+ε)) :
    4*(width m:ℝ)*t ≤ (4*V*(2:ℝ)^(1+ε)) * (width m:ℝ)^(9/4+ε) := by
  have hm : (1:ℝ) ≤ width m := by unfold width; push_cast; linarith
  have h₂ : (width (2*m):ℝ) ≤ 2 * width m := by unfold width; push_cast; linarith
  have h₃ : (width m:ℝ) * (width m:ℝ)^(1+ε) ≤ (width m:ℝ)^(9/4+ε) := by
    nth_rw 1 [← Real.rpow_one (width m:ℝ)]
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  calc
    _ ≤ 4*(width m:ℝ)*(V*(2*(width m:ℝ))^(1+ε)) := by
      have hu := ht.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) h₂ (by linarith : 0 ≤ 1+ε)) hv.le)
      gcongr
    _ = (4*V*(2:ℝ)^(1+ε)) * ((width m:ℝ) * (width m:ℝ)^(1+ε)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      ring
    _ ≤ _ := by gcongr
end Square
end Rank2.Local
