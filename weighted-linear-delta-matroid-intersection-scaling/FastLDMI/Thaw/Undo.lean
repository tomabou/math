import FastLDMI.Peel.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Thaw
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}

/-- Lowering a single event. Cross contacts outside that scope are final. -/
def undo (o : Event V K) (A : Matrix V V K) : Matrix V V K :=
  Matrix.of fun i j => A i j +
    (if i ∈ o.scope ∧ j ∈ o.scope then
     A i o.hub * dir false o j + dir false o i * A o.hub j else 0)

theorem off (o : Event V K) (A : Matrix V V K) {i j : V}
    (h : ¬(i ∈ o.scope ∧ j ∈ o.scope)) : undo o A i j = A i j := by
  simp [undo,h]

theorem on (o : Event V K) (A : Matrix V V K) (a : i ∈ o.scope) (b : j ∈ o.scope) :
    undo o A i j = A i j + (A i o.hub * dir false o j + dir false o i * A o.hub j) := by
  simp [undo,a,b]

theorem congruence (s : Legal C o) (i j : V)
    (B : Matrix V V K) (z : B o.hub o.hub = 0) :
    ((Veil.act o)ᵀ * B * Veil.act o) i j =
    B i j + (B i o.hub * dir false o j + dir false o i * B o.hub j) := by
  have x (i j : V) : ((Shear.add o.hub (dir false o))ᵀ * B) i j = B i j + dir false o i * B o.hub j := by
    rw [← transpose_transpose ((Shear.add o.hub (dir false o))ᵀ * B),transpose_mul,transpose_transpose,
      transpose_apply,Shear.right,transpose_apply,transpose_apply,mul_comm (B _ _)]
  rw [← map_false s.on,show Shear.map false o = Shear.add o.hub (dir false o) from rfl,
    Shear.right,x,x,z]
  ring

theorem switches {o' : Event V K} 
    (d : Disjoint o.scope o'.scope) (A : Matrix V V K) :
    undo o (undo o' A) = undo o' (undo o A) := by
  ext i j
  by_cases e : i ∈ o.scope ∧ j ∈ o.scope
  · have a : i ∉ o'.scope := disjoint_left.mp d e.1
    have b : j ∉ o'.scope := disjoint_left.mp d e.2
    rw [off _ _ (fun h => a h.1),on _ _ e.1 e.2,on _ _ e.1 e.2,
      off _ _ (fun h => a h.1),off _ _ (fun h => a h.1),off _ _ (fun h => b h.2)]
  rw [off _ _ e]
  by_cases g : i ∈ o'.scope ∧ j ∈ o'.scope
  · have a : i ∉ o.scope := disjoint_left.mp d.symm g.1
    have b : j ∉ o.scope := disjoint_left.mp d.symm g.2
    rw [on _ _ g.1 g.2,on _ _ g.1 g.2,off _ _ e,
      off _ _ (fun h => a h.1),off _ _ (fun h => b h.2)]
  rw [off _ _ g,off _ _ g,off _ _ e]

end
end FastLDMI.Thaw
