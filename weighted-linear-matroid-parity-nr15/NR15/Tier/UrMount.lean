import NR15.Tier.UqMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

theorem Under.fiber (u : Under m τ φ X₀ H₀ side) (x : i ∈ X₀) (h : i ∉ H₀) :
    part τ.root (τ.root i) = {i,φ i} ∧ φ i ≠ i ∧ φ (φ i) = i ∧
      Even (τ.base i + τ.base (φ i)) := by
  have t := τ.fixed i
  have b := (u.closed i).mpr x
  have p : i ∈ part τ.root (τ.root i) := rfl
  rcases u.serves _ b t with ⟨j,e,r,y⟩|⟨_,_,_,r,y⟩
  · have v : j ∈ part τ.root (τ.root i) := r.symm ▸ (by simp)
    have d := (u.closed j).mp (show τ.root j ∈ X₀ by rw [show τ.root j = _ from v];exact b)
    obtain ⟨_,m,l,f⟩ := u.approved.pair _ _ b d y t r
    replace m := Int.even_iff.mpr m
    rw [r] at p
    rcases Set.mem_insert_iff.mp p with p|p
    · rw [r,p,t,l]
      exact ⟨rfl,e,f,by rw [add_comm];exact m⟩
    change i = j at p
    rw [← p] at e r y v d l f m
    rw [r,f]
    exact ⟨Set.pair_comm ..,e.symm,l,m⟩
  exact False.elim (h (u.cut _ _ _ y (r ▸ p)))

theorem Under.region (u : Under m τ φ X₀ H₀ side) (c : X ⊆ X₀) (h : ∀ i ∈ X, i ∉ H₀)
    (b : ∀ i, i ∈ X ↔ g i ∈ X) (r : Roots τ.root g χ p (piles n z) K M) :
    Region X τ.root φ g := by
  have a (i j : Fin n) (e : τ.root i = τ.root j) : i ∈ X ↔ j ∈ X := by
    have t : g j = g i := (r.trees _ (r.fixed i)).closed i rfl j e
    rw [b i,b j,t]
  have t₀ (i : Fin n) (m : i ∈ X) := u.fiber (c m) (h i m)
  have t (i : Fin n) (m : i ∈ X) : τ.root (φ i) = τ.root i := by
    change φ i ∈ part τ.root (τ.root i)
    rw [(t₀ _ m).1]
    simp
  refine ⟨⟨fun i m => (a _ _ (t i m)).mpr m,fun i m => (t₀ i m).2.1,
    fun i m => (t₀ i m).2.2.1,fun i m => (a _ _ (τ.fixed i)).mpr m,t,?_,
    fun i _ => τ.fixed i⟩,b,fun i e => mt (a _ _ (τ.fixed i)).mp e⟩
  intro i m j _ e
  have f : j ∈ part τ.root (τ.root i) := e.symm
  rw [(t₀ _ m).1] at f
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,eq_comm] using f

end NR53.Repair.Actual.Middle.Veil
