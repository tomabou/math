import NR15.Flag.ChimeMove
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
open NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {π π₁ τ : Fin n → ℤ} {ρ θ : Fin n → Fin n} {χ : Fin n → Bool}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F} {f : Mem ℕ} {I : Finset ℕ}
  {m lit : Mem Bool} {i j : Fin n} {Z : Set (Fin n)} {z : Lens F} {r : Size}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR15.Root.Mid NR15.Root.Tilt Lens
variable [NeZero n] {ψ : Fin n → Bool} {w : Set (Fin n) → Bool → Prop}
  {a : ℕ} {r₀ : Option ℕ} {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {α β : Spin.Structure (Fin n)} {l₀ : ℤ}

open NR15.Root.Cargo NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
variable {V : Type} [Fintype V] [DecidableEq V] {rel : Fin n → Fin n → Prop}
    {P : Parent F V n o rel} {start : V → ℕ} {rates : ℕ → ℕ} {entries : V → Act F n}
    {g u v : Part F n} {j₀ : V}
local notation "emb" => Function.Embedding.refl (Fin n)

open NR53.Wedge.Recover Agenda
variable {log : Binder F} {t : ℕ} {e : Fin n ≃ Fin n} {g₀ v₀ : Part F n} {R T : ℕ}

theorem credit_fixed (z : Sectors P.base P.pieces start u.chart) (f₀ : Cycle.FixedOn P.base e)
    (k : ℕ) (i : Fin n) :
    credit P start u N H (some k) (e i) = credit P start u N H (some k) i := by
  by_cases h : e i = i
  · rw [h]
  unfold credit
  refine sum_congr rfl ?_
  intro j hj
  obtain ⟨a,p,q⟩ := z.seen j (mem_range.mp hj)
  have abs (x : Fin n) (m : x ∈ Old.area n u.chart j) : e x = x :=
    f₀ a x (z.inside a j p q x m)
  have m : i ∉ Old.area n u.chart j := mt (abs _) h
  have n₀ : e i ∉ Old.area n u.chart j := fun r => h (e.injective (abs _ r))
  simp [buried,dueAt,m,n₀]

theorem Link.close_at (p : Link N H u g₀ v₀ (credit P start u N H))
    (q : Link N H u g v (credit P start u N H))
    (h : Journey N H a e g₀ g R T) (f₀ : Cycle.FixedOn P.base e)
    (z : Sectors P.base P.pieces start u.chart)
    (st : P.now g.shape g.owner g.fees (signs g.bits) log t entries) :
    Journey N H a e v₀ v 0 T := by
  refine p.transport q h ?_ (credit_fixed z f₀)
  intro i m
  obtain ⟨j,r⟩ := (st.2.1.hidden i).mp (q.held m)
  exact f₀ j i r

end NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
