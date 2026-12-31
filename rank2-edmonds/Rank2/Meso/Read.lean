import Rank2.Meso.Related

/-! Certificate for projected entries from the primary panel alone. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso.Cache
open Matrix Run Code Pencil Polynomial
open Forest Internal Transfer

open Forest.PredictionCode

variable {A : Wire} {m p h w : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {C : Mid m K} {b : Right m K}
    {Y : Memory m p} {S : Finset (Line m)} {i : I} {j : Line m}
    {R : Matrix (Line m) J K} {M : Matrix I (Line m) K}
    {q : Bank A I (Line m)} {y : Code A (Forecast.Rows m)}

theorem projected (ha : Y.forest.Valid C b R)
    (hy : Cost g y x (measured Y.cover.parent C b (levels m)) 0 h)
    (hj : j ∈ S) (hq : ∀ k ∈ needs Y S, Gives g (q i k) x (M i k) w h) :
    Gives g (Forecast.project Y.cover q y i j) x ((M*Y.forest.Q C b) i j) (2*w+12) (4*h+7) := by
  have hn := hq _ (direct Y hj)
  unfold Forecast.project
  split
  · next h =>
    let t := Y.cover.owner j.1 h
    have hs := Y.cover.owner_mem j.1 h
    dsimp only
    split
    · next ht =>
      let u : Y.forest.Chosen := ⟨t,ht⟩
      have he := extra Y hj
      rw [rep_eq ht hs] at he
      have hm := (hq _ he).divide (Forecast.on_tree hy t (ha.pivot u).1)
      have hu := hn.sub (hm.mul (Forecast.on_tree hy t hs))
      rw [ha.active_entry (t := u) hs]
      rw [div_eq_mul_inv] at hu
      exact hu.weaken (by omega) (by omega)
    · next ht =>
      rw [ha.raw_entry (Bool.eq_false_iff.mpr ht) hs]
      exact hn.weaken (by omega) (by omega)
  · next h =>
    rw [ha.zero_entry (Bool.eq_false_iff.mpr h)]
    exact (Gives.zero g x).weaken (by omega) (by omega)

end Rank2.Meso.Cache
