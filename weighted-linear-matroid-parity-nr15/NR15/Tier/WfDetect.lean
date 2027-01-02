import NR15.Tier.WaShared
import NR15.Tier.SwTest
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

theorem detect_local (a : Taped (orderTag n κ).Known r o α π p σ T A₀)
    (ord : o + α.nodes = k + 1) (when : k ≥ o)
    (loc : area n κ k = L) (who : pin n κ k = s)
    (eq : ∀ i ∈ L, init i = π i)
    (f : Ext F (Fin n → F) →ₗ[F] F)
    (see : ∃ i ∈ L, i ≠ s ∧ f (basisElt F i * basisElt F s) ≠ 0) :
    ∃ w b x y, T w b x y ∧ OnAxes L x ∧ f y ≠ 0 ∧
      ∃ Z, Pick α Z ∧ weight init Z = w ∧ x = A₀ (term F Z.reverse) := by
  induction a with
  | void | pair => simp only [Structure.nodes] at ord; omega
  | @merge o α β π p σ T U A B u v d l m =>
    rw [Structure.nodes] at ord
    by_cases q : β.nodes = 0
    · obtain ⟨w,b,x,y,h,t,z,Z,w₀,j,e⟩ := l (by omega) when eq
      refine ⟨w,b,x,y,⟨_,_,_,_,_,_,_,_,h,v.built.good.sound.empty,
        (add_zero _).symm,(add_zero _).symm,(mul_one _).symm,(mul_one _).symm⟩,t,z,_,.both w₀ (Retie.blank_pick β),?_,?_⟩
      · rwa [List.append_nil]
      rw [read_merge u.built.confined v.built.confined d w₀ (Retie.blank_pick β)]
      rw [show term F ([]:List (Fin n)).reverse = 1 from rfl,v.built.confined.one,mul_one,e]
    · obtain ⟨w,b,x,y,h,t,z,Z,w₀,j,e⟩ := m (by omega) (by omega) eq
      refine ⟨w,b,x,y,⟨_,_,_,_,_,_,_,_,u.built.good.sound.empty,h,
        (zero_add _).symm,(zero_add _).symm,(one_mul _).symm,(one_mul _).symm⟩,t,z,_,.both (Retie.blank_pick α) w₀,?_,?_⟩
      · exact j
      rw [read_merge u.built.confined v.built.confined d (Retie.blank_pick α) w₀]
      rw [show term F ([]:List (Fin n)).reverse = 1 from rfl,u.built.confined.one,one_mul,e]
  | @raise o α π p σ T A l a v h H child pos held al legal off small low all entry _ =>
    rw [Structure.nodes] at ord
    have t : k = o+α.nodes := by omega
    subst k
    rw [known_area (κ:=κ) entry] at loc
    rw [known_pin (κ:=κ) entry] at who
    subst L s
    obtain ⟨i,m,e,q⟩ := see
    obtain ⟨y,⟨w,d,x,g⟩,r⟩ := (span_detect (all l pos).span f).mpr
      ⟨_,Or.inr ⟨i,m,e,rfl⟩,q⟩
    have b := Built.raise child.built pos held al legal off small low all (h:=h)
    obtain ⟨Z,w₀,r₁,_,e₁⟩ := (b.reads _ _ _).mp ⟨_,g⟩
    exact ⟨w,d,x,y,g,b.good.located g,r,Z,w₀,
      (Rule.reweight Z init π (fun i w => eq _ (w₀.belongs i w))).trans r₁,e₁⟩
  | adjust h _ e t =>
    refine t ord when ?_
    intro i w
    have c := h.span.inside k when (by omega) i (show i ∈ area n κ k from loc.symm ▸ w)
    exact (eq i w).trans (e i c).1.symm

end NR15.Radius

