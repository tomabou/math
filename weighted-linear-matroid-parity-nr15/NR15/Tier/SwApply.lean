import NR15.Tier.SwWitness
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

variable {f : Ext F (Fin n → F)} {k₁ m₁ : ℤ}
theorem price_pair (h : Exposure p σ l m₁ e f) (legal : Legal p σ F₀)
    (a : ∀ j, v j ≠ 0 → k₁ ≤ p j)
    (t : tested F₀ v (axis F i) e ≠ 0) : k₁ + p i ≤ l := by
  rw [tested_eq] at t
  have r := ((((h.contract legal.zero_slack).forget_side).cut_pair (shadow (p:=p) (z:=v)
    (u:=-k₁) (fun j y => by have := a j y;omega))).cut_pair (axis_test p 0 i).priced).scalar.1 t
  omega

theorem compare_pick (u : Built r α π p (tones n a) T A₀)
    (t : respects (Recording.label τ) α) (a₀ : Tolls τ init)
    (x : ∀ i, init i ≤ π i + 8)
    (m : Built false β π' p' σ' T' B₀)
    (g : respects (Recording.label τ) β) (k₀ : β.zone = Set.univ) (w : Tolls τ π')
    (c : Pulls D (mat B₀) (mat A₀))
    (f₀ : physical (forestForm (extra s d K) A₀) = physical (forestForm F₀ B₀))
    (legal : Legal p' σ' F₀)
    (p₀ : ∀ j, (D *ᵥ axis F s) j ≠ 0 → l ≤ p' j) (d₀ : D *ᵥ v = axis F i)
    {b y : ℤ} {f : Ext F (Fin n → F)} (h : T y b e f)
    (z : sample2 (axis F s) v e ≠ 0) (n₀ : -2 ≤ b) :
    l + p' i ≤ y + slack a π init := by
  obtain ⟨Z,q,rfl,rfl,rfl⟩ := (u.reads _ _ _).mp ⟨_,h⟩
  obtain ⟨Y,b,h⟩ := carry_pick u q t (Phys.Reader.binary τ) m g k₀
  have q₀ := slack_upper x (u.distinct q) n₀
  rw [equal_weight a₀ w q (Actual.paired u t),
    show weight π' Z = weight π' Y from (h.map π').sum_eq] at q₀
  obtain ⟨z₀,y₀⟩ := (m.reads (weight π' Y) (weight σ' Y) (B₀ (term F Y.reverse))).mpr
    ⟨Y,b,rfl,rfl,rfl⟩
  apply le_trans _ q₀
  apply price_pair (m.good.sound.bound y₀).1 legal p₀
  obtain ⟨r,u₀⟩ := term_perm (F:=F) ((List.reverse_perm Z).trans (h.trans (List.reverse_perm Y).symm))
  rw [← extra_test (K:=K) (d:=d),test_common u.operator u.confined.one m.operator
    m.confined.one c f₀,d₀,u₀,map_smul,map_smul] at z
  exact fun e => z (by rw [e,smul_zero])

end NR15.Radius
