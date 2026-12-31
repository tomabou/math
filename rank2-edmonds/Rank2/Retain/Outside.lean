import Rank2.Retain.Rank

/-! Tests of the outgoing transfer. -/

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
variable {s : Shelf m k} {f f' : Jobs m}
variable {E E' : Finset (Line m)} {G : Area m} {φ : K →+* F} {uF : Line m → F}

def Stops (B : Mid m K) (S : Area m) (v u : T → K) :=
  Clip B (B * replicateCol Unit u) S v

def outgoing (B : Mid m K) (S : Area m) (v : T → K) :=
  let f := liftHom m K
  trail (B.map f) (rad S K) (f ∘ v)

theorem stops_iff :
    Stops B S v u ↔ outgoing B S v ⬝ᵥ (liftHom m K ∘ u) = 0 := by
  rw [Stops,clip_iff]
  dsimp only
  rw [Matrix.map_mul,← Matrix.mul_assoc]
  constructor
  · intro hh
    exact congrFun (congrFun hh ()) ()
  · intro hh
    ext _ _
    exact hh

theorem stops_at (o : Policy m) (c : K) :
    Stops B S v (normal o c) ↔
      outgoing B S v o.ends.l = liftHom m K c * outgoing B S v o.ends.r := by
  rw [stops_iff]
  simp only [dotProduct,Function.comp_apply,normal,map_sub,
    apply_ite (liftHom m K),map_one,map_zero,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,mul_one]
  simp [mul_comm,sub_eq_zero]

theorem stops_single (e : T) :
    Stops B S v (Pi.single e 1) ↔ outgoing B S v e = 0 := by
  rw [stops_iff]
  simp [dotProduct,Pi.single_apply,apply_ite (liftHom m K),mul_ite]

def outside (B : Mid m K) (S : Area m) (v : T → K) (e : T) :=
  if e.1 ∈ S then 0 else outgoing B S v e

theorem project_row (ha : (A * proj S K) = A) :
    let φ := liftHom m K
    A.map φ * res ((B * proj S K).map φ) (displacement (Large.boolSet univ) 0) =
    A.map φ * res (B.map φ) (scales (rad S K)) := by
  intro f
  have he : Large.boolSet (univ : Area m) = Forest.all m := by ext i; simp [Large.boolSet,Forest.all]
  have hx : (proj S K).map f * displacement (Forest.all m) 0 = scales (rad S K) := by
    rw [show (proj S K).map f = Forest.mask (bit S) _ from Forest.mask_map ..,
      Forest.mask_displacement (s:=Forest.all m) _ (fun _ _ => rfl),generic_zero]
    rfl
  have hu : A.map f * scales (rad S K) = A.map f * displacement (Forest.all m) 0 := by
    rw [← hx,← Matrix.mul_assoc,← Matrix.map_mul,ha]
  unfold res
  rw [he,Matrix.map_mul,Matrix.mul_assoc _ ((proj S K).map f),hx,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,hu]

theorem Flat.on_zone (hv : H.Valid) (hS : Pocket H.toRoute j S) :
    H.rows j * proj S K = H.rows j := by
  ext α e
  change (H.rows j * Forest.mask (bit S) K) α e = _
  rw [Forest.mul_mask]
  by_cases h : e.1 ∈ S
  · rw [ite_eq_left (bit_true.mpr h)]
  rw [ite_eq_right (fun he => h (bit_true.mp he))]
  exact (Flat.support_axis hv (fun hu => h (hS.base hu)) α).symm

theorem outside_row (B : Mid m K) (S : Area m) (A : Matrix I T K) (i : I) :
    let f := liftHom m K
    (A.map f * res (B.map f) (scales (rad S K)) * (B.map f - (B * proj S K).map f)).row i =
    outside B S (A.row i) := by
  intro f
  funext e
  rw [Matrix.map_mul,Matrix.mul_sub,← Matrix.mul_assoc]
  simp only [Matrix.row_apply,Matrix.sub_apply,proj,mask_map]
  rw [show mask (bit S) (FunctionField m K) = Forest.mask (bit S) _ from rfl,Forest.mul_mask]
  by_cases he : e.1 ∈ S
  · rw [ite_eq_left (bit_true.mpr he),sub_self,outside,ite_eq_left he]
  rw [ite_eq_right (mt bit_true.mp he),sub_zero,outside,ite_eq_right he]
  rfl

end Rank2.Local

