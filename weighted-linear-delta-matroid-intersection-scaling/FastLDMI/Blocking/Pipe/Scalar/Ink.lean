import FastLDMI.Blocking.Pipe.Scalar.PivotPrice
import FastLDMI.Arms.TF.Engine

/-! Write consecutive cells from the circuit output without touching the other cells of a row. -/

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

namespace Physical
variable {x : Physical N K} {A : Sq K N} {f : Fin k → Fin N}
    {Y : Sq K k} {mask₀ : Flags N}

open Arms.TF
open scoped Matrix
variable {E : Arms.TF.Engine (Fin N) K} {F : Book (Fin N) K m}
    {w : Fin N → K} {u : Fin N} {ys : List K}

def ink (w : Fin N → K) (b : ℕ) : List K → Result (Fin N → K)
  | [] => ⟨w,readNode 0+produce 1⟩
  | y :: ys =>
    if h : b < N then
      let r := ink (Function.update w ⟨b,h⟩ y) (b+1) ys
      ⟨r.value,readNode 2+test1+store1+arith1+callWith 3+r.cost+produce 1⟩
    else ⟨w,readNode 2+test1+produce 1⟩

theorem ink_time (w : Fin N → K) (b : ℕ) (ys : List K) :
    (ink w b ys).cost ≤ 32*ys.length+8 := by
  induction ys generalizing w b with
  | nil => simp only [ink,List.length_nil];scalar_charges
  | cons y ys ih =>
    rw [ink,List.length_cons]
    split
    · rename_i h
      have := ih (Function.update w ⟨b,h⟩ y) (b+1);scalar_charges
    · scalar_charges

theorem ink_keep (d : u.val < b ∨ b + ys.length ≤ u.val) :
    (ink w b ys).value u = w u := by
  induction ys generalizing w b with
  | nil => rfl
  | cons y ys ih =>
    rw [ink]
    split
    · rename_i h
      rw [List.length_cons] at d
      have e : u ≠ ⟨b,h⟩ := fun f => by have : u.val = b := congrArg Fin.val f;omega
      exact (ih (by omega : u.val < b+1 ∨ b+1+ys.length ≤ u.val)).trans
        (Function.update_of_ne e _ _)
    · rfl

theorem ink_at (h : j < ys.length) (e : u.val = b+j) :
    (ink w b ys).value u = ys[j] := by
  induction ys generalizing w b j with
  | nil => simp at h
  | cons y ys ih =>
    have z : b < N := by omega
    rw [ink,dif_pos z]
    cases j with
    | zero =>
      simp only [add_zero] at e
      have : u = ⟨b,z⟩ := Fin.ext e
      exact (ink_keep (Or.inl (show u.val < b+1 by omega))).trans
        (by rw [this,Function.update_self];rfl)
    | succ i =>
      rw [List.length_cons] at h
      rw [List.getElem_cons_succ]
      exact ih (by omega) (b:=b+1) (by omega)

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
