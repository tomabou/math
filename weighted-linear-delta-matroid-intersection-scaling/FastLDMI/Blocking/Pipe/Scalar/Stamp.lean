import FastLDMI.Blocking.Pipe.Scalar.PostColumn

/-! A rectangular scatter is two sparse loops, each with the explicitly generated lane addresses. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

open Mosaic
open Physical (Stroke)
namespace Wall
variable {ℓ z : ℕ} {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {u v : Fin N} {i₀ i₁ : Fin n}
  {w : Fin N → K} {xs : List (Physical.Stroke N K)}
variable {x : Data ℓ N K}

theorem fill_sparse (f : Fin N → Result W) (y : Fin N → W) (js : List (Fin N)) (i : Fin N) :
    (Setup.fill f y js).value i = if i ∈ js then (f i).value else y i := by
  induction js with
  | nil => simp [Setup.fill]
  | cons j js ih =>
    by_cases e : i=j
    · subst j;simp [Setup.fill]
    simp [Setup.fill,e,ih]

theorem fill_time (f : Fin N → Result W) (y : Fin N → W) (js : List (Fin N))
    (h : ∀ i, (f i).cost ≤ t) :
    (Setup.fill f y js).cost ≤ js.length*(t+30)+6 := by
  induction js with
  | nil => simp only [Setup.fill];scalar_charges
  | cons j js ih =>
    have := h j
    simp only [Setup.fill,List.length_cons,Nat.add_mul,one_mul]
    scalar_charges

def portion (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) :=
  let t := Activation.lane n true
  let y := walk (fun i => Result.mk (l.site p i) (2*arith1+produce 1)) t.value
  Result.mk y.value (callWith 2+t.cost+callWith 2+y.cost+produce 1)

theorem portion_eq (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) :
    (portion l p).value = (List.finRange n).map (l.site p) := by
  simp only [portion,Activation.lane,if_true,walk_value]

theorem portion_has (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) (i : Fin N) :
    i ∈ (portion l p).value ↔ l.block i = p := by
  rw [portion_eq,List.mem_map]
  constructor
  · rintro ⟨v,_,rfl⟩;rw [l.block_site]
  rintro rfl
  exact ⟨_,List.mem_finRange _,l.site_pair i⟩

theorem portion_time (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) :
    (portion l p).cost ≤ 36*n+24 := by
  have y := walk_cost (n:=2*arith1+produce 1)
    (fun i => Result.mk (l.site p i) (2*arith1+produce 1)) (Activation.lane n true).value
    (fun _ _ => le_rfl)
  simp only [portion,Activation.lane_length,Activation.lane_time,arith1,produce,store1,returnArgs,pass1,fields,fetch1] at y ⊢
  scalar_charges

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
