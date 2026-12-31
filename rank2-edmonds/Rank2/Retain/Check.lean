import Rank2.Family.Ban

/-! The column normal to a stored equation, with a mask for the
equations consumed by earlier crossings. -/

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

def normal (o : Policy m) (c : K) (r : T) :=
  (if r = o.ends.l then (1:K) else 0) - if r = o.ends.r then c else 0

def normals (l : Log m K) (E : Finset (Line m)) : Mid m K :=
  of fun r e => if e ∈ E then 0 else
    match l.recs e with
    | some o => normal o (l.raw e) r
    | none => 0

theorem unused (l : Log m K) (he : e ∈ E) (r : T) :
    normals l E r e = 0 := by simp [normals,he]

theorem on_record (he : l.recs e = some o) (hE : e ∉ E) (r : T) :
    normals l E r e = normal o (l.raw e) r := by simp [normals,he,hE]

theorem test_record (he : l.recs e = some o) (hE : e ∉ E) (φ : K →+* F) (u : T → F) :
    (u ᵥ* (normals l E).map φ) e = u o.ends.l - φ (l.raw e) * u o.ends.r := by
  simp only [vecMul,dotProduct,Matrix.map_apply,on_record he hE,normal,map_sub,
    apply_ite φ,map_one,map_zero,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,mul_one]
  simp [mul_comm]

def Consistent (l : Log m K) (E : Finset T) (φ : K →+* F) (u : T → F) :=
  ∀ e ∉ E, ∀ o, l.recs e = some o → u o.ends.l = φ (l.raw e) * u o.ends.r

theorem normal_iff : uF ᵥ* (normals l E).map φ = 0 ↔ Consistent l E φ uF := by
  constructor
  · intro h e hE o he
    apply sub_eq_zero.mp
    rw [← test_record he hE,h,Pi.zero_apply]
  · intro h
    ext e
    by_cases hE : e ∈ E
    · simp [vecMul,dotProduct,unused _ hE]
    cases he : l.recs e with
    | none => simp [vecMul,dotProduct,normals,he]
    | some o => rw [test_record he hE,Pi.zero_apply,sub_eq_zero];exact h _ hE _ he

theorem normal_zero (hl : Clean g h B D l) (hv : l.flat.In v) (E : Finset T) :
    v ᵥ* normals l E = 0 := by
  have hh : Consistent l E (RingHom.id K) v :=
    fun _ _ _ he => (hl.sound.rep _).mp hv _ _ he
  exact normal_iff.mpr hh

theorem from_normal (hl : Clean g h B D l) (hv : v ᵥ* normals l ∅ = 0) :
    l.flat.In v := by
  have he := (normal_iff (φ:=RingHom.id K) (l:=l) (E:=∅) (uF:=v)).mp hv
  exact (hl.sound.rep _).mpr (fun _ _ hh => he _ (notMem_empty _) _ hh)

theorem mul_normals (hl : Clean g h B D l) (ha : ∀ i, l.flat.In (A.row i)) (E : Finset T) :
    A * normals l E = 0 := by
  ext i e
  exact congrFun (normal_zero hl (ha i) E) e

end Rank2.Local

