import FastLDMI.Thaw.Tape

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Fold
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Scant Peel Thaw
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
variable {E : Fin k → Event V K} {N : ℕ → Matrix V V K} {X : Matrix V V K}

def layer (E : Fin k → Event V K) (A : Matrix V V K) (t : ℕ) :=
  Thaw.lower ((List.ofFn E).drop t).reverse A

@[simp] theorem start (E : Fin k → Event V K) (A : Matrix V V K) :
    layer E A 0 = Thaw.lower (List.ofFn E).reverse A := by simp [layer]

@[simp] theorem finish (E : Fin k → Event V K) (A : Matrix V V K) :
    layer E A k = A := by
  rw [layer,List.drop_eq_nil_of_le (by simp)];rfl

theorem prev (E : Fin k → Event V K) (A : Matrix V V K) (u : Fin k) :
    layer E A u.val = undo (E u) (layer E A (u.val+1)) := by
  have d : u.val < (List.ofFn E).length := by simp
  rw [layer,List.drop_eq_getElem_cons d,List.getElem_ofFn,List.reverse_cons,
    Thaw.lower,List.foldl_append];rfl

theorem lower_one (g : Legal C o) (j : IsUnit (Veil.act o).det) (A : Matrix V V K) :
    (Veil.act o)ᵀ * Table.inBasis (Veil.act o) A * (Veil.act o) = A := by
  let H := Veil.act o
  have y : Hᵀ * (H⁻¹)ᵀ = 1 := by rw [← transpose_mul,nonsing_inv_mul H j,transpose_one]
  change Hᵀ * Table.inBasis H A * H = A
  rw [Table.inBasis,← Matrix.mul_assoc,← Matrix.mul_assoc,y,Matrix.one_mul,Matrix.mul_assoc,
    nonsing_inv_mul H j,Matrix.mul_one]

theorem undo_same (t : Legal C o) (z : Alt B₀) (i j : V) (u : i ∈ o.scope)
    (v : j ∈ o.scope) (k : ∀ x ∈ o.scope, ∀ y ∈ o.scope, A₀ x y = B₀ x y) :
    undo o A₀ i j = ((Veil.act o)ᵀ * B₀ * (Veil.act o)) i j := by
  rw [Thaw.on _ _ u v,k _ u _ v,k _ u _ t.hub,k _ t.hub _ v,congruence t i j B₀ (z.diag _)]

end
end FastLDMI.Fold
