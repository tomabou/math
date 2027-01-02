import NR15.Tier.WfDetect
import NR15.Tier.SwApply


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


theorem local_witness (u : Taped (orderTag n κ).Known r o α π p (tones n a) T A₀)
    (ord : o + α.nodes = k + 1) (when : k ≥ o)
    (loc : area n κ k = L) (who : pin n κ k = s)
    (eq : ∀ i ∈ L, init i = π i)
    (h : i ∈ L) (ne : i ≠ s) (m : v i ≠ 0) :
    ∃ w b x y, T w b x y ∧ sample2 (axis F s) v x ≠ 0 ∧
      w ≤ p s + p i ∧ (∃ Z, Pick α Z ∧ weight init Z = w ∧ x = A₀ (term F Z.reverse)) := by
  let c := restrictRow s L v
  have ce : c i ≠ 0 := by simpa [c,restrictRow,h,ne] using m
  obtain ⟨l,low,j,d,w⟩ := bid_exists p 0 (z:=c) (fun t => ce (by rw [t];rfl))
  have z : j ∈ L ∧ j ≠ s := by by_contra g;simp [c,restrictRow,g] at d
  simp only [sub_zero] at low w
  have y : sample2 (axis F s) (shadeRow p (-l) c) (basisElt F j * basisElt F s) ≠ 0 := by
    rw [sample_axis z.2,shadeRow,ite_eq_left (by omega: -l + p j = 0)]
    exact neg_ne_zero.mpr d
  obtain ⟨r,t,x,Y,h,g,b,read⟩ := detect_local u ord when loc who eq _ ⟨j,z.1,z.2,y⟩
  have e := (u.built.good.sound.bound h).1
  obtain ⟨i₀,g₀⟩ := sample_price e low b
  rw [sample_restrict g] at g₀
  exact ⟨r,t,x,Y,h,g₀,by have := low i ce;omega,read⟩

theorem compare_local (u : Built r α π p (tones n a) T A₀)
    (t : respects (Recording.label τ) α) (a₀ : Tolls τ init)
    (m : Built false β π' p' σ' T' B₀)
    (g : respects (Recording.label τ) β) (k₀ : β.zone = Set.univ) (w : Tolls τ π')
    (c : Pulls D (mat B₀) (mat A₀))
    (f₀ : physical (forestForm (extra s d K) A₀) = physical (forestForm F₀ B₀))
    (legal : Legal p' σ' F₀)
    (p₀ : ∀ j, (D *ᵥ axis F s) j ≠ 0 → l ≤ p' j) (d₀ : D *ᵥ v = axis F i)
    (q : Pick α Z) (z : sample2 (axis F s) v (A₀ (term F Z.reverse)) ≠ 0) :
    l + p' i ≤ weight init Z := by
  obtain ⟨Y,b,h⟩ := carry_pick u q t (Phys.Reader.binary τ) m g k₀
  rw [equal_weight a₀ w q (Actual.paired u t),
    show weight π' Z = weight π' Y from (h.map π').sum_eq]
  obtain ⟨z₀,y₀⟩ := (m.reads (weight π' Y) (weight σ' Y) (B₀ (term F Y.reverse))).mpr
    ⟨Y,b,rfl,rfl,rfl⟩
  apply price_pair (m.good.sound.bound y₀).1 legal p₀
  obtain ⟨r,u₀⟩ := term_perm (F:=F) ((List.reverse_perm Z).trans (h.trans (List.reverse_perm Y).symm))
  rw [← extra_test (K:=K) (d:=d),test_common u.operator u.confined.one m.operator
    m.confined.one c f₀,d₀,u₀,map_smul,map_smul] at z
  exact fun e => z (by rw [e,smul_zero])

end NR15.Radius

