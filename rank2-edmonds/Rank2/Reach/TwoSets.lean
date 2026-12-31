import Rank2.Reach.Clear

/-! Two independent tuples. Every mixture is an injective renaming of
one generic tuple. Specialization is done before division. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal

abbrev TwinPol (m : ℕ) (K : Type) [CommSemiring K] := MvPolynomial (Fin m × Bool) K
abbrev Twin (m : ℕ) (K : Type) [Field K] := FractionRing (TwinPol m K)

def high (m : ℕ) (K : Type) [Field K] : K →+* Twin m K :=
  (algebraMap (TwinPol m K) _).comp MvPolynomial.C

def target (K : Type) [Field K] (s : Support m) : Fin m → Twin m K :=
  fun i => algebraMap (TwinPol m K) _ (MvPolynomial.X (i,s i))

def imb (K : Type) [Field K] (s : Support m) : Pol m K →+* Twin m K :=
  (algebraMap (TwinPol m K) _).comp
    (MvPolynomial.rename (R:=K) (fun i => (i,s i))).toRingHom

theorem imb_inj (K : Type) [Field K] (s : Support m) : Function.Injective (imb K s) := by
  have hi : Function.Injective (fun i => (i,s i)) := fun _ _ e => congrArg Prod.fst e
  exact (IsFractionRing.injective (TwinPol m K) (Twin m K)).comp
    (MvPolynomial.rename_injective _ hi)

def lift (K : Type) [Field K] (s : Support m) : FunctionField m K →+* Twin m K :=
  IsFractionRing.lift (imb_inj K s)

theorem lift_ground (K : Type) [Field K] (s : Support m) (x : K) :
    lift K s (liftHom m K x) = high m K x := by
  rw [lift,liftHom,RingHom.comp_apply,IsFractionRing.lift_algebraMap]
  simp [imb,high]

theorem lift_coords (K : Type) [Field K] (s : Support m) :
    lift K s ∘ vars m K = target K s := by
  funext i
  rw [Function.comp_apply,vars,generic,if_pos (show Support.all m i = true from rfl),lift,IsFractionRing.lift_algebraMap]
  simp [imb,target]

theorem lift_matrix (s : Support m) (A : Matrix I J K) :
    (A.map (liftHom m K)).map (lift K s) = A.map (high m K) := by
  ext i j
  exact lift_ground .. 

theorem lift_res (B : Matrix T T K) (s : Support m) :
    Resolves (B.map (high m K)) (scales (target K s))
      ((res (B.map (liftHom m K)) (scales (vars m K))).map (lift K s)) := by
  have h := resolves_map (of_regular (good B)) (lift K s)
  rw [lift_matrix,scales_map,lift_coords] at h
  exact h

theorem target_regular (B : Matrix T T K) (s : Support m) :
    regular (B.map (high m K)) (scales (target K s)) := (lift_res B s).regular

theorem lift_outL (A : Matrix I T K) (B : Matrix T T K) (s : Support m) :
    (outL (A.map (liftHom m K)) (B.map (liftHom m K)) (vars m K)).map (lift K s) =
      outL (A.map (high m K)) (B.map (high m K)) (target K s) := by
  simp only [outL,moveL,Matrix.map_add (lift K s) (map_add _),Matrix.map_mul,lift_matrix,
    (lift_res B s).res_eq]

theorem lift_inR (B : Matrix T T K) (D : Matrix T J K) (s : Support m) :
    (inR (B.map (liftHom m K)) (D.map (liftHom m K)) (vars m K)).map (lift K s) =
      inR (B.map (high m K)) (D.map (high m K)) (target K s) := by
  simp only [inR,moveR,Matrix.map_add (lift K s) (map_add _),Matrix.map_mul,lift_matrix,
    (lift_res B s).res_eq]

def Two (A : Matrix I T K) (B : Matrix T T K) (D : Matrix T J K) (s : Support m) :=
  ∀ (F : Type) [Field F] (f : K →+* F) (x y : Fin m → F),
    regular (B.map f) (scales x) → regular (B.map f) (scales y) →
    mixed (A.map f) (B.map f) (D.map f) s x y = 0

def allX (m : ℕ) : Support m := fun _ => false
def allY (m : ℕ) : Support m := fun _ => true

theorem of_generic (h : mixed (A.map (high m K)) (B.map (high m K)) (D.map (high m K)) s
    (target K (allX m)) (target K (allY m)) = 0) : Two A B D s := by
  let c : K →+* TwinPol m K := MvPolynomial.C
  let xx : Fin m → TwinPol m K := fun i => MvPolynomial.X (i,false)
  let yy : Fin m → TwinPol m K := fun i => MvPolynomial.X (i,true)
  let R := mixedTop (A.map c) (B.map c) (D.map c) s xx yy
  let g := algebraMap (TwinPol m K) (Twin m K)
  have hg : R.map g = 0 := by
    unfold R
    rw [mixedTop_map]
    exact (mixedTop_zero (target_regular _ _) (target_regular _ _)).mpr h
  have he : R = 0 := by
    apply Matrix.ext; intro i j
    apply IsFractionRing.injective (TwinPol m K) (Twin m K)
    change R.map g i j = g 0
    rw [hg,map_zero,Matrix.zero_apply]
  intro F _ f x y hx hy
  let e := MvPolynomial.eval₂Hom f (fun i : Fin m × Bool => if i.2 then y i.1 else x i.1)
  have e₀ {U V : Type} (M : Matrix U V K) : (M.map c).map e = M.map f := by
    ext i j
    simp [c,e]
  have e₁ : e ∘ xx = x := by funext i; simp [e,xx]
  have e₂ : e ∘ yy = y := by funext i; simp [e,yy]
  have hm : R.map e = 0 := by rw [he,Matrix.map_zero e (map_zero e)]
  unfold R at hm
  rw [mixedTop_map,e₀,e₀,e₀,e₁,e₂] at hm
  exact (mixedTop_zero hx hy).mp hm

end Rank2.Reach
