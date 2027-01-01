import FastLDMI.Blocking.Pipe.Scalar.LedgerRow

/-! Lengths, number of outstanding terms and cost of all the elected columns. -/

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

variable {f : Fin k → Fin N} {a : Rect K N k} {b : Rect K k N}
    {is : List (Fin k)} {mask₀ : Flags N}

theorem extend_bounds (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (f : Fin k → Fin N)
    (a : Rect K N k) (b : Rect K k N) (h : is.Nodup) :
    mass (extend l f a b x is).value = mass x + is.length ∧
    (∀ p, ((extend l f a b x is).value.pending p).length = (x.pending p).length +
      (is.toFinset.filter (fun j => l.block (f j) = p)).card) ∧
    (extend l f a b x is).cost ≤ is.length*(10*N+90)+6 := by
  induction is generalizing x with
  | nil =>
    simp only [extend,List.length_nil,List.toFinset_nil,filter_empty,card_empty,add_zero,
      zero_mul,zero_add]
    exact ⟨trivial,fun _ => trivial,by scalar_charges⟩
  | cons i is ih =>
    obtain ⟨d,e⟩ := List.nodup_cons.mp h
    obtain ⟨y,w,u⟩ := ih (admit x (l.block (f i)) (factorCell a b i).value) e
    have m : i ∉ is.toFinset := by simpa
    simp only [extend,List.length_cons,List.toFinset_cons,y,admit_mass,w,admit_length]
    refine ⟨by omega,?_,?_⟩
    · intro p
      have v : i ∉ is.toFinset.filter (fun j => l.block (f j) = p) :=
        fun g => m (mem_filter.mp g).1
      by_cases t : l.block (f i) = p <;> simp [filter_insert,t,v] <;> omega
    simp only [factorCell_eq] at u ⊢
    rw [Nat.add_mul,one_mul]
    scalar_charges

def change (l : Mosaic.Layout n ℓ N) (f : Fin k → Fin N) (a : Rect K N k)
    (b : Rect K k N) (j i : Fin N) (v : Fin k) :=
  if l.block (f v) = l.block j then a i v * b v j else 0

theorem extend_cell (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (f : Fin k → Fin N)
    (a : Rect K N k) (b : Rect K k N) (h : is.Nodup) (j i : Fin N) :
    cell l (extend l f a b x is).value j i =
      cell l x j i + ∑ v ∈ is.toFinset, change l f a b j i v := by
  induction is generalizing x with
  | nil => simp [extend]
  | cons u is ih =>
    obtain ⟨d,e⟩ := List.nodup_cons.mp h
    have m : u ∉ is.toFinset := by simpa
    simp only [extend,List.toFinset_cons,sum_insert m,ih _ e,admit_cell,factorCell_eq,
      add_assoc,change]

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
