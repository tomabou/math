import FastLDMI.Peel.All
import FastLDMI.Canopy.Close

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Peel
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Ridge Crossing Scant
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable [DecidableEq K]

/-- Proof data used to amortize all the chains of the same chronology. -/
structure Costs (v : Axis V) (M R p : ℕ) (D : Finset V) (r : List (Event V K)) : Prop where
  size : r.length ≤ v.len
  path : ∃ (P : Input V K) (U : Finset V), Nonempty (Unroll.Path P U r.get)
  depth : Bounded r.get (R*M)
  short : Short r.get
  overlap : ∃ c, Width r.get D c ∧ (∑ a, c a) ≤ p

theorem costs (L : Unroll.Path P U r.get) {X : Store V K}
    (a : L.x r.length = stripe X)
    (y : r.length ≤ Fintype.card V)
    (j : X.Cap (R*M)) (z : Tier.Normal (Fintype.card V + 1) .empty All X)
    (w : ∃ c, Width r.get D c ∧ (∑ a, c a) ≤ p) (v : Axis V) :
    Costs v M R p D r := by
  refine ⟨y.trans_eq v.length_eq.symm,⟨P,U,⟨L⟩⟩,L.depth a j,?_,w⟩
  apply short_of_trimmed (n:=Fintype.card V + 1) L _ (Nat.lt_succ_self _)
  rw [a]
  exact trimmed z (fun _ => trivial)

theorem main (F : Setup T K v w M β R) (y : Costs v M R p D r) (b : Bool)
    (l h : ℕ) (A : Matrix V W K) :
    (applyTo T v w M (M^2) b D l h r A).Ensures
      (fun B => Bᵀ = Aᵀ * transport b (omitFlag D l h) r)
      (limit M β R p) := by
  obtain ⟨d,⟨P,U,⟨L⟩⟩,e,f,c,g,h₀⟩ := y
  have q := (apply_ok F L e f g d l h b A).mono (upper F d h₀ _ _)
  rwa [List.ofFn_get] at q

/-- Simultaneous action on both arguments of a bilinear form. -/
def both (T : MM.Seed) (v : Axis V) (M n : ℕ) (b : Bool) (D : Finset V)
    (l h : ℕ) (r : List (Event V K)) (A : Matrix V V K) := do
  let P ← applyTo T v v M n b D l h r A
  let Q ← tab v fun i => tab v fun j => do
    let u ← read P j
    read u i
  let B ← applyTo T v v M n b D l h r (Matrix.of Q)
  let U ← tab v fun i => tab v fun j => do
    let u ← read B j
    read u i
  ref (Matrix.of U)

theorem both_val (F : Setup T K v v M β R) (y : Costs v M R p D r) (b : Bool)
    (l h : ℕ) (A : Matrix V V K) :
    let H := transport b (omitFlag D l h) r
    (both T v M (M^2) b D l h r A).Ensures (fun B => B = Hᵀ * A * H)
      (limit M β R p + 1 + (4 + v.len*(4+v.len*11+4) + 1 +
        (limit M β R p + 1 + (4 + v.len*(4+v.len*11+4) + 1 + 1)))) := by
  intro H
  unfold both
  apply (main F y b l h A).then_do
  intro P e
  apply after_time (tab_le _ (n:=4+v.len*11) fun _ => tab_le _ (n:=7) fun _ => le_rfl)
  apply (main F y b l h _).then_do
  intro B d
  change Bᵀ = Pᵀᵀ * H at d
  rw [e,transpose_mul,transpose_transpose] at d
  apply after_time (tab_le _ (n:=4+v.len*11) fun _ => tab_le _ (n:=7) fun _ => le_rfl)
  exact ⟨d,le_rfl⟩

end
end FastLDMI.Peel
