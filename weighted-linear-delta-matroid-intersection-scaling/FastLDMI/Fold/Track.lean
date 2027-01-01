import FastLDMI.Fold.Layer

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Fold
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Scant Peel Thaw
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
variable {E : Fin k → Event V K} {N : ℕ → Matrix V V K} {X : Matrix V V K}

/-- The response script is allowed to change hubs. Its physical components
and the order of their formation are inherited from the original forest. -/
structure Track (s E : Fin k → Event V K) (N : ℕ → Matrix V V K) : Prop where
  scope : ∀ a, (E a).scope = (s a).scope
  legal : ∀ a, Legal (E a).scope (E a)
  update : ∀ a : Fin k, N (a.val+1) = Veil.act (E a) * N a

def form (N : ℕ → Matrix V V K) (X : Matrix V V K) (t : ℕ) := Table.inBasis (N t) X

def trace (E : Fin k → Event V K) (N : ℕ → Matrix V V K) (X : Matrix V V K) :=
  layer E (form N X k)

namespace Track
variable (r : Track s E N) (h : Alt X)
include r h

theorem step (a : Fin k) :
    (Veil.act (E a))ᵀ * form N X (a.val+1) * Veil.act (E a) = form N X a := by
  rw [form,r.update,inBasis_mul]
  exact lower_one (r.legal a) (fan_unit (r.legal a).on) _

theorem full (a : Fin k) (i j : V) :
    form N X a i j = form N X (a.val+1) i j +
      (form N X (a.val+1) i (E a).hub * dir false (E a) j +
      dir false (E a) i * form N X (a.val+1) (E a).hub j) := by
  have z := Table.inBasis_alt h (N (a.val+1))
  have b := congruence (r.legal a) i j (form N X (a.val+1)) (z.diag _)
  rw [r.step h] at b
  exact b

theorem away {a : Fin k} (x : i ∉ (s a).scope) (y : j ∉ (s a).scope) :
    form N X a i j = form N X (a.val+1) i j := by
  rw [r.full h,(r.legal a).zero false (by rwa [r.scope] : i ∉ (E a).scope),
    (r.legal a).zero false (by rwa [r.scope] : j ∉ (E a).scope)]
  simp

theorem agree {a : Fin k} (A : Matrix V V K)
    (d : ∀ i ∈ (s a).scope, ∀ j ∈ (s a).scope, A i j = form N X (a.val+1) i j)
    (x : i ∈ (s a).scope) (y : j ∈ (s a).scope) :
    undo (E a) A i j = form N X a i j := by
  rw [← r.scope a] at d x y
  rw [undo_same (r.legal _) (Table.inBasis_alt h (N (a.val+1))) _ _ x y d]
  exact congrArg (fun z : Matrix V V K => z i j) (r.step h a)

end Track

end
end FastLDMI.Fold
