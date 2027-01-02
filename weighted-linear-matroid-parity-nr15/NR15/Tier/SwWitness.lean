import NR15.Tier.SwCheap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

variable {Z Z' : List (Fin n)} {init : Fin n → ℤ}

open Spin.Deferred
variable {h g : Fin n → F} {e : Ext F (Fin n → F)}
local notation "dt" => dotProductEquiv F (Fin n)

theorem test_witness (u : Taped (orderTag n κ).Known r o α π p (tones n a) T A₀)
    (ord : o + α.nodes = k + 1) (when : k ≥ o)
    (loc : area n κ k = L) (who : pin n κ k = s)
    (h : i ∈ L) (ne : i ≠ s) (m : v i ≠ 0) :
    ∃ w b x y, T w b x y ∧ sample2 (axis F s) v x ≠ 0 ∧
      w ≤ p s + p i ∧ -2 ≤ b := by
  let c := restrictRow s L v
  have ce : c i ≠ 0 := by simpa [c,restrictRow,h,ne] using m
  obtain ⟨l,low,j,d,w⟩ := bid_exists p 0 (z:=c) (fun t => ce (by rw [t];rfl))
  have z : j ∈ L ∧ j ≠ s := by by_contra g;simp [c,restrictRow,g] at d
  simp only [sub_zero] at low w
  have y : sample2 (axis F s) (shadeRow p (-l) c) (basisElt F j * basisElt F s) ≠ 0 := by
    rw [sample_axis z.2,shadeRow,ite_eq_left (by omega: -l + p j = 0)]
    exact neg_ne_zero.mpr d
  obtain ⟨r,t,x,Y,h,g,b⟩ := detect_last u ord when loc who _ ⟨j,z.1,z.2,y⟩
  have e := (u.built.good.sound.bound h).1
  obtain ⟨i₀,g₀⟩ := sample_price e low b
  rw [sample_restrict g] at g₀
  exact ⟨r,t,x,Y,h,g₀,by have := low i ce;omega,sample_side e g₀⟩

end NR15.Radius
