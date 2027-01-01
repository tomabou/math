import FastLDMI.Blocking.Pipe.Scalar.LanePiece

/-! A full lane refresh uses one rectangular product. Other lanes are left untouched. -/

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

theorem load_time (l : Mosaic.Layout n ℓ N) (h : (x.pending j').length ≤ 2*n) :
    (load l j' x).cost ≤ 240*(n*n) := by
  have y := (walk_cost (n:=12*n+23) (crop l j') (x.pending j')
    (fun r _ => by rw [crop_eq])).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
  have e := Nat.le_mul_of_pos_left n l.positive
  have z := l.positive
  simp only [load,MM.tabulate_uniform,MM.loopCost,fields,callWith,produce,store1,fetch1,
    sendArgs,pass1,returnArgs,arith1]
  ring_nf at y e ⊢
  omega

def drain (l : Mosaic.Layout n ℓ N) (θ : MM.Kernels) (x : Data ℓ N K) (p : Fin ℓ) :
    Result (Data ℓ N K) :=
  let p₁ := load l p x
  let p₂ := flush θ p₁.value
  let p₃ := stamp l p p₂.value.base x.base
  ⟨⟨p₃.value,Function.update x.pending p []⟩,
    callWith 3+p₁.cost+callWith 2+p₂.cost+3*fetch1+callWith 4+p₃.cost+
      pass1+store1+produce 2⟩

theorem drain_length (l : Mosaic.Layout n ℓ N) (θ : MM.Kernels)
    (x : Data ℓ N K) (p i : Fin ℓ) :
    ((drain l θ x p).value.pending i).length = if i = p then 0 else (x.pending i).length := by
  by_cases e : i=p <;> simp [e,drain]

theorem drain_value (a : Permit θ N q C) (l : Mosaic.Layout n ℓ N)
    (h : (x.pending j').length ≤ 2*n) (d : l.block u = l.block v) :
    cell l (drain l θ x j').value u v = cell l x u v := by
  have y : (cut l j' x).pending.length ≤ 2*n := by rwa [cut_len]
  simp only [drain,cell,load_value,flush_value a l.positive y,stamp_cell]
  by_cases t : l.block u = j'
  · have s : l.block v = j' := d.symm.trans t
    rw [if_pos ⟨t,s⟩,t,Function.update_self,cut_cell,←s,l.site_pair,←d,l.site_pair]
    simp [delta,cell,d]
  rw [if_neg (by exact fun e => t e.1),Function.update_of_ne t]

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
