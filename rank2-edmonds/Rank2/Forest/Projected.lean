import Rank2.Forest.Forecast
import Rank2.Forest.Columns

/-! An entry of a right-projected table uses at most two original
entries and two already computed prediction entries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Forecast
open Internal Code Run PredictionCode

variable {A : Wire} {m w h n : ℕ} {K H I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {C : Mid m K} {b : Right m K}
    {F : Atlas m H} {hF : Charge.Covers F} {R : Matrix (Line m) J K}
    {M : Matrix I (Line m) K} {q : Bank A I (Line m)} {y : Code A (Rows m)}

def project (hF : Charge.Covers F) (q : Bank A I (Line m)) (y : Code A (Rows m)) :
    Bank A I (Line m) :=
  fun i j =>
    if h : F.active j.1 then
      let t := hF.owner j.1 h
      let k := F.outPivot t
      if F.selected t then
        .sub (q i j) (.mul (.divide (q i k) (.atIdx (.atIdx y k.1) k.2))
          (.atIdx (.atIdx y j.1) j.2))
      else q i j
    else .lit false

theorem projected [Fintype H]
    (ha : F.Valid C b R)
    (hy : Cost g y x (measured hF.parent C b (levels m)) 0 h)
    (hq : Delivers g q x M w h) :
    Delivers g (project hF q y) x (M * F.Q C b) (2*w+12) (4*h+7) := by
  intro i j
  unfold project
  split
  · next hj =>
    let t := hF.owner j.1 hj
    have hs := hF.owner_mem j.1 hj
    dsimp only
    split
    · next ht =>
      let u : F.Chosen := ⟨t,ht⟩
      have hn := (hq i (F.outPivot t)).divide (on_tree hy t (ha.pivot u).1)
      have he := (hq i j).sub (hn.mul (on_tree hy t hs))
      rw [ha.active_entry (t := u) hs]
      rw [div_eq_mul_inv] at he
      exact he.weaken (by omega) (by omega)
    · next ht =>
      rw [ha.raw_entry (Bool.eq_false_iff.mpr ht) hs]
      exact (hq i j).weaken (by omega) (by omega)
  · next hj =>
    rw [ha.zero_entry (Bool.eq_false_iff.mpr hj)]
    exact (Gives.zero g x).weaken (by omega) (by omega)

def identity (A : Wire) (m : ℕ) : Bank A (Line m) (Line m) :=
  fun i j => .lit (decide (i = j))

theorem identity_ok (g : Gauge K) (x : A K) (m : ℕ) :
    Delivers g (identity A m) x (1 : Mid m K) 1 2 := by
  intro i j
  rw [Matrix.one_apply]
  by_cases he : i = j
  · simp only [identity,he,decide_true,↓reduceIte]
    exact Gives.one g x
  · simp only [identity,he,decide_false,↓reduceIte]
    exact Gives.zero g x

def dense (A : Wire) (hF : Charge.Covers F) : Code (Both A (Rows m)) (Mat (Line m) (Line m)) :=
  .matrix (project hF (identity _ m) .snd)

theorem dense_ok [Fintype H]
    (ha : F.Valid C b R)
    (hy : Low g h (Rows m) (measured hF.parent C b (levels m))) (hh : 2 ≤ h) (x : A K) :
    Cost g (dense A hF) (x,measured hF.parent C b (levels m)) (F.Q C b)
      (matCost (m*2) (m*2) 14) (4*h+7) := by
  have hj := (identity_ok g (A := Both A (Rows m))
    (x,measured hF.parent C b (levels m)) m).weaken le_rfl hh
  have he := projected ha (Cost.snd x hy) hj
  rw [Matrix.one_mul] at he
  have ht := he.pack
  simp only [Line,Fintype.card_prod,Fintype.card_fin] at ht
  exact ⟨ht,he.small⟩

end Rank2.Forest.Forecast
