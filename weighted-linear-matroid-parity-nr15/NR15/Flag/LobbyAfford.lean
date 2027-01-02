import NR15.Flag.LobbyReserve


set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby
open NR53 Finset Skew Skew.Hubs Wedge Phys Front
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle Veil Veil.Release
open NR53.Branched NR53.Branched.Refill NR53.Branched.Restart
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open Phys.Reader
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n h k : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {a : Layout p S n} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {s : S ⊆ S₀} {c d : Upper (Fin n)} {α β : Spin.Structure (Fin n)}
    {f ρ φ : Fin n → Fin n} {π q τ σ η : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)}
    {E A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {δ l l' : ℤ} {j i : Fin n} {P : Set (Fin n)}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Wedge.Recover NR53.Wedge.Spin.Deferred.Ledger
variable [NeZero n] {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {Y : H → FamilyOut F (Fin n)} {x y : Cabinet F} {v : Grid F}
    {B K₀ : Matrix (Fin n) (Fin n) F}
    {M₀ : (Fin n → F) →ₗ[F] (Fin n → F)}
    {G : Wedge.Form F (Fin n → F)} {m : Menu n}

theorem positive {r₀ : Bool} (b : Upper.Build r₀ c ρ π τ σ Q A₀) (u : c.Site l α) : 0 < l := by
  revert u
  induction b with
  | real => exact fun h => False.elim h
  | cut b =>
    intro e
    obtain ⟨rfl,_⟩ := e
    exact b
  | merge _ _ _ i j => exact fun h => h.elim i j
  | raise _ _ _ _ _ _ _ _ _ i => exact i
  | adjust _ _ _ i => exact i

theorem change_abs (b : PayIn c f π q) (t : i ∈ c.zone) :
    |q (f i) - π (f i)| = |q i - π i| := by
  by_cases h : i = f i
  · exact congrArg (fun j => |q j - π j|) h.symm
  have k := b i t h
  rw [show q (f i) - π (f i) = -(q i - π i) by omega,abs_neg]

theorem Margin.afford {κ : Replace.Packet F} {M : ℕ} {r₀ : Bool}
    (e : Margin c κ M) (b : Upper.Build r₀ c ρ π τ σ Q A₀)
    (h : Labels f ρ c) (u : PayIn c f π (leafPrice n y))
    (origin : ∀ i ∈ c.zone, leafPrice n x i = π i)
    (slot : ∀ i : Fin n, Repair.length (piles n x i) = allowance κ i.val)
    (r : ∀ i : Fin n, Veil.Reserved i x y M) :
    Room c f π (leafPrice n y) := by
  intro l α t j g
  obtain ⟨i,v,w⟩ := e _ _ t
  have s : f j = f i := (Set.ext_iff.mp (named h t v).2 j).mpr g
  have a := (r i).2.2
  rw [origin i (t.zone v),slot i,← change_abs u (t.zone v)] at a
  rw [s]
  have k := positive b t
  have := abs_le.mp a
  omega

theorem received (j : Front.Walk R x Y y) (dep : ∀ i, TrueDepth (piles n x i))
    (z : leftTime x ≤ k) (i : Fin n) :
    Veil.Reserved i x y k := (reserved j dep i).mono (Int.ofNat_le.mpr z)

theorem pay (w : Veil.Payments f q τ)
    (origin : ∀ i ∈ c.zone, τ i = π i) (stable : ∀ i ∈ c.zone, f i ∈ c.zone) :
    PayIn c f π q := by
  intro i b y
  rw [w i y,origin i b,origin _ (stable i b)]

end NR15.Flag.Lobby
