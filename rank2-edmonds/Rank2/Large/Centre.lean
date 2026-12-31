import Rank2.Large.Comparison

/-! A pass in both trials certifies the required additive gap for the original problem. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}


open Compress

def baseInstance (v₀ : Data n p m K) (s : Support m) (t : Fin m → K)
    (P : Matrix (Fin p) (Fin n) K) : Instance m (Fin n) (Fin p) K :=
  let A := atPoint v₀ s t
  ⟨left A P (Pencil.u v₀),feedback P (Pencil.u v₀) (v v₀),right A P (v v₀)⟩

def low (D : Instance m I J K) (a : Named m r) :=
  response D.L D.C D.R a.W ≤ 254*r^3184

omit [DecidableEq K] [DecidableEq J] in
theorem pass {E : Matrix a.F I K} (hr : 1 ≤ r) (hm : m ≤ r^3200)
    (ha : a.Valid D.L (active s)) (he : E * pick D.L a.F = 1)
    (h₁ : low D a) (h₂ : low (secondary D a E) a) (t : Fin m → K) :
    let f := liftHom m K
    (D.L.map f * res (D.C.map f) (displacement s t) * D.R.map f).rank ≤ 534*r^3184 := by
  let f := liftHom m K
  let D' := Instance.mk (D.L.map f) (D.C.map f) (D.R.map f)
  have h₁' := (displaced_rank D a.W t).trans h₁
  have h₂' := (displaced_rank (secondary D a E) a.W t).trans h₂
  obtain ⟨he',hp⟩ := project_map he f
  have h₀ : ((cols D'.L).contract a.F).r a.A ≤ 2*(2*Paint.error (r^8)) :=
    hp.trans_le ha.data.parts.projected_rank
  have eq : secondary D' a (E.map f) =
      Instance.mk ((secondary D a E).L.map f) ((secondary D a E).C.map f)
      ((secondary D a E).R.map f) := secondary_map .. 
  have hs := of_regular (displacement_regular (secondary D a E).C (boolSet a.W) t)
  change Resolves ((secondary D a E).C.map f) _ _ at hs
  have eqL := congrArg Instance.L eq
  have eqC := congrArg Instance.C eq
  have eqR := congrArg Instance.R eq
  dsimp only [D'] at eqL eqC eqR
  rw [← eqL,← eqC,← eqR] at h₂'
  rw [← eqC] at hs
  exact (both_upper (of_regular (displacement_regular D.C s t))
    (of_regular (displacement_regular D.C (boolSet a.W) t))
    (displacement_off ha.sub) he' hs h₀ h₁' h₂').trans (Budget.gap ha hr hm)

omit [DecidableEq K] in
theorem close {j : ℕ} {E : Matrix a.F (Fin n) K} (hr : 1 ≤ r) (hm : m ≤ r^3200)
    (hp : Elim.Pivot (atPoint v₀ s t) j P)
    (ha : a.Valid (baseInstance v₀ s t P).L (active s))
    (he : E * pick (baseInstance v₀ s t P).L a.F = 1)
    (h₁ : low (baseInstance v₀ s t P) a)
    (h₂ : low (secondary (baseInstance v₀ s t P) a E) a) :
    Stage.Close v₀ s t (534*r^3184) := by
  rw [Stage.Close,gap_formula hp,numeric,hp.rank]
  exact Nat.add_le_add_left (pass hr hm ha he h₁ h₂ t) _

end Rank2.Large.Batch
