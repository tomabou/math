import NR15.Blank.Credit
import NR15.Flag.LobbyReserve
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby

open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR15.Root NR15.Root.Slice NR15.Root.Weave Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n N H a b i j k m p q s : ℕ}
  {χ ψ : Fin n → Bool} {L U V : Set (Fin n)} {v : Bool} {ζ : Fin n}
  {μ ν : Replace.Packet F} {c d : Upper (Fin n)}

open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable [NeZero n] {ρ φ : Fin n → Fin n} {w : Set (Fin n) → Bool → Prop}
  {l h : ℤ} {α β : Spin.Structure (Fin n)}

variable {e f : Fin n ≃ Fin n} {g : Upper (Fin n)} {τ : Fin n → Fin n}
  {θ : Fin n → Bool} {κ : Replace.Packet F} {r r' r'' t t' t'': ℕ}

abbrev dues (N H x : ℕ) (κ : Replace.Packet F) (χ : Fin n → Bool)
    (c : Upper (Fin n)) (ρ : Fin n → Fin n) :=
  ledger κ χ (charged N H x χ ∅) c ρ

/-- The permutation e sends a new axis to its old name.
Here r bounds the highest new temporary cut and t bounds actual elapsed time. -/
structure Passage (N H a : ℕ) (e : Fin n ≃ Fin n)
    (c : Upper (Fin n)) (ρ : Fin n → Fin n) (μ : Replace.Packet F) (χ : Fin n → Bool)
    (d : Upper (Fin n)) (φ : Fin n → Fin n) (ν : Replace.Packet F) (ψ : Fin n → Bool)
    (r t : ℕ) : Prop where
  hidden : ∀ i, i ∈ d.hidden ↔ e i ∈ c.hidden
  site : ∀ h β, d.Site h β → ∃ l α, c.Site l α ∧ β.zone = e ⁻¹' α.zone ∧
    ∀ i ∈ β.zone,
      |(h + allowance ν i.val) - (l + allowance μ (e i).val)| ≤ (t:ℤ) ∧
      sizeAt N H ψ β.zone (φ i) = sizeAt N H χ α.zone (ρ (e i))
  roof : ∀ (i : Fin n), i ∈ d.hidden → allowance ν i.val ≤ max r (allowance μ (e i).val) + t
  due : ∀ x, a+2 ≤ x → ∀ i, dues N H x ν ψ d φ i ≤ dues N H x μ χ c ρ (e i) + t

theorem Passage.idle : Passage N H a (Equiv.refl _) c ρ μ χ c ρ μ χ 0 0 := by
  refine ⟨fun _ => Iff.rfl,fun h β z => ⟨h,β,z,rfl,?_⟩,?_,?_⟩
  · intro i _
    exact ⟨by simp,rfl⟩
  · intro i _
    simp
  · intro x _ i
    simp

namespace Passage
variable (v₀ : Passage N H a e c ρ μ χ d φ ν ψ r t)
include v₀

theorem more (z : r ≤ r') (q : t ≤ t') : Passage N H a e c ρ μ χ d φ ν ψ r' t' := by
  refine ⟨v₀.hidden,?_,fun i u => (v₀.roof i u).trans (Nat.add_le_add (max_le_max z le_rfl) q),
    fun x y i => (v₀.due x y i).trans (Nat.add_le_add_left q _)⟩
  intro h β m
  obtain ⟨l,α,w,b,o⟩ := v₀.site _ _ m
  exact ⟨l,α,w,b,fun i u => ⟨(o i u).1.trans (by exact_mod_cast q),(o i u).2⟩⟩
 
theorem trans (u : Passage N H a f d φ ν ψ g τ κ θ r' t') :
    Passage N H a (f.trans e) c ρ μ χ g τ κ θ (max r r') (t+t') := by
  refine ⟨fun i => (u.hidden i).trans (v₀.hidden (f i)),?_,?_,?_⟩
  · intro h β w
    obtain ⟨l₁,γ,m,y,o⟩ := u.site _ _ w
    obtain ⟨l,α,z,b,a₀⟩ := v₀.site _ _ m
    refine ⟨l,α,z,by rw [y,b];rfl,?_⟩
    intro i j
    have k : f i ∈ γ.zone := by rw [y] at j;exact j
    refine ⟨?_,(o i j).2.trans (a₀ _ k).2⟩
    have x := abs_le.mp (o i j).1
    have v := abs_le.mp (a₀ _ k).1
    rw [Equiv.trans_apply]
    apply abs_le.mpr
    omega
  · intro i j
    have x := u.roof i j
    have y := v₀.roof _ ((u.hidden i).mp j)
    rw [Equiv.trans_apply]
    omega
  · intro x y i
    exact (u.due x y i).trans ((Nat.add_le_add_right (v₀.due x y (f i)) t').trans_eq (Nat.add_assoc ..))

theorem reserve (w : Margin c μ s) (b : m + t ≤ s) :
    Margin d ν m := by
  intro h β k
  obtain ⟨l,α,z,y,o⟩ := v₀.site _ _ k
  obtain ⟨i,j,q⟩ := w _ _ z
  obtain ⟨i,rfl⟩ := e.surjective i
  have x : i ∈ β.zone := by rw [y];exact j
  have v := abs_le.mp (o _ x).1
  exact ⟨i,x,by omega⟩

end Passage

end NR15.Flag.Lobby
