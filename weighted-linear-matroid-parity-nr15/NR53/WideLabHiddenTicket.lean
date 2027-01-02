import NR53.WideLabHiddenPort

/-! A single admissibility proof from the original full stack and its rank and size bounds. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
variable {ι : Type*} {Λ : ι → ℝ} {γ : Fin n → Bool} {δ : ℝ}
namespace Hidden
open Phys.Reader

open Wedge.Spin
variable {α β : Spin.Structure (Fin n)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {κ : Replace.Packet F} {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {π σ : Fin n → ℤ} {R : Reduce.Peel.State F}

open Repair Repair.Actual Spin.Fold
variable {W M : (Fin n → F) →ₗ[F] (Fin n → F)} {μ : Fin n → Fin n}
  {Q : Fin n → F × F} {G₀ : Matrix (Fin n) (Fin n) F}
  {board : Flip.Board F} {Y : Set (Fin n)}

open Replace.Passage

variable {N U : ℕ} {w : ι → Flip.Board F} {n₀ r₀ : ι → ℕ}
  {y₀ : ι → Cabinet F} {a₀ : ι → Tables}

variable {m ℓ₀ c d₀ : ℕ}

variable {η : ℕ} {η₀ N₀ : ι → ℕ}

structure Ticket (n r η N : ℕ) (x : Cabinet F) (a : Tables) (board : Flip.Board F) : Prop where
  length : x.1.1.1.1.1 = (n,r)
  positive : 0 < η
  broad : η^12 ≤ N
  room : Room n r (η^12) N (keep a x) board

theorem allowEntry [NeZero n] (q : Verified x C (Recording.label τ) s) (z : r ≤ n)
    (b : x.1.1.1.1.1 = (n,r)) (e : s = tones n r) (t : Matched x (Recording.label τ) s)
    (w : ∀ i : Fin n, Pile.Sums i.val (x.2 i.val))
    (l : Flip.Encodes board C (rowBits n r))
    (a : n ≤ 200*N) (g : 0 < η) (r₁ : r ≤ η^12) (k : η^12 ≤ N)
    (u : Collect.Rapid.units n (Roll.layer x) ≤ 152*N*logFactor N)
    (d : logFactor (Roll.depth (Roll.layer x)) ≤ 8*logFactor (200*N)) (D H : ℕ) :
    Ticket n r η N x (tables n r D H x) board := by
  obtain ⟨T,h⟩ := Projection.inverse_exists q z D H
  have v := source q z b e D H w
  have y := callable v (from_cabinet q z b e t h)
  have ll := measures q z b D H
  exact ⟨b,g,k,a,z,r₁,pow_pos g _,k,ll.2.trans u,(logFactor_mono ll.1).trans d,v,y,l.size,rows_le l⟩

theorem paid_ticket (e : 0 < δ)
    (q : ∀ i, Ticket (n₀ i) (r₀ i) (η₀ i) (N₀ i) (y₀ i) (a₀ i) (w i)) :
    Paid F (fun i => (Uncut.thin (y₀ i),a₀ i,w i))
      (fun i => project (y₀ i) (a₀ i) (w i))
      (fun i => reserve δ (η₀ i ^ 12) (N₀ i)) :=
  paid_project e (fun i => (q i).length) (fun i => (q i).room.start)
    (fun i => (q i).room.setup) (fun i => (q i).room.funding e)

end Hidden
end NR53.Branched.Rescan.Period
