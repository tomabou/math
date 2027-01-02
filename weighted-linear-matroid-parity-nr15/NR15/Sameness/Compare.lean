import NR15.Sameness.Local
import NR15.Tier.SwApply
import NR15.Sameness.Column
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sameness

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}
variable {χ : Fin n → Bool} {K C J G D : Matrix (Fin n) (Fin n) F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β : Spin.Structure (Fin n)} {π' p' : Fin n → ℤ}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ H₁ : Form F (Fin n → F)}
  {X : Type} {τ : Reprice.Task X n}
open Phys.Reader.Collect.ByOwner
variable [NeZero n]
open Matrix NR15.Leaflet
variable {D' G' J' : Matrix (Fin n) (Fin n) F} {t₀ : ℤ} {χ' : Fin n → Bool}
  {c' : Deck F n} {κ' : Replace.Packet F}
open NR15.Radius
variable {R : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {g : Spin A₀} {g' : Spin A₁} {t₁ : ℤ} {Q : FamilyOut F (Fin n)}
variable {Z Y : List (Fin n)} {r₀ : Bool} {σ : Fin n → ℤ}
  {v w : Fin n → F} {E : Ext F (Fin n → F)}
  {A B : Type} {init : Fin n → ℤ}
set_option maxHeartbeats 720000
theorem Comparable.inequality [Fintype X]
    (z : Comparable A₀ A₁ H₀ H₁ D G (Recording.label τ))
    (a : Built false α π p s P A₀) (b : Built false β π' p' s Q A₁)
    (t : respects (Recording.label τ) α) (u : respects (Recording.label τ) β)
    (keep : ∀ Z, Pick α Z → tested H₀ w v (A₀ (term F Z.reverse)) ≠ 0 →
      tested H₁ (D *ᵥ w) (D *ᵥ v) (A₁ (term F Z.reverse)) ≠ 0)
    (l : α.zone = L) (l' : β.zone = L)
    (x₀ : Tolls τ init) (x₁ : Tolls τ π') (h : ∀ i, init i ≤ π i + 8)
    (legal : Wedge.Legal p' s H₁) (p₀ : ∀ j, (D *ᵥ w) j ≠ 0 → t₀ ≤ p' j)
    (d₀ : D *ᵥ v = axis F i)
    {b₁ : ℤ} {E' : Ext F (Fin n → F)} (e : P t₁ b₁ E E')
    (g : tested H₀ w v E ≠ 0) :
    t₀ + p' i ≤ t₁ + slack π init L := by
  obtain ⟨Z,r,rfl,rfl,rfl⟩ := (a.reads _ _ _).mp ⟨_,e⟩
  obtain ⟨Y,q,m⟩ := move_set a r t (Phys.Reader.binary τ) b u (l.trans l'.symm)
  have e₁ := cheap h (a.distinct r) (L:=L) (fun i v => l ▸ r.belongs i v)
  rw [equal_weight x₀ x₁ r (Actual.paired a t),
    show weight π' Z = weight π' Y from (m.map π').sum_eq] at e₁
  obtain ⟨_,f⟩ := (b.reads (weight π' Y) (weight s Y) (A₁ (term F Y.reverse))).mpr
    ⟨Y,q,rfl,rfl,rfl⟩
  refine le_trans (price_pair (b.good.sound.bound f).1 legal p₀ ?_) e₁
  obtain ⟨c,y⟩ := term_perm (F:=F) ((List.reverse_perm Z).trans (m.trans (List.reverse_perm Y).symm))
  have k := keep Z r g
  rw [d₀,y,map_smul,map_smul] at k
  exact fun h => k (by rw [h,smul_zero])


end NR15.Sameness
