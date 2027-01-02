import NR15.Root.HiCrop
import NR15.Root.HiSettledPlace

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical
namespace Tuning
open NR53 NR53.Branched NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Branched.Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop
variable {δ : Gap (Fin n)}

open NR53.Postorder.Split NR53.Phase
variable {S₀ : Table} {U : Copy F} {v₀ : Addr} {z : Depot F}
    {ν : Reprice.Task (Ordinary.Name p S) n} {u : Ordinary.Answer}


theorem refit_place (v₁ : Placed τ a e U.1 U.2.1 U.2.2)
    (t : ∀ i, τ.toll (.inl i) = pairFee J w i)
    (u : Holds A w L J S a d v₀ l U.1.2.1) (b : Latched δ a α q U.1.2.1 true U.1.2.2)
    (y : Twin a (shades n U.1.2.1))
    (d₀ : Divided U.1 S₀) (r₀ : ∀ i j : ↥S, 
        2*L.dist i.val j.val ≤ δ.val (a.unit i) (a.unit j)) :
    Local L S (convert (refolded U S₀)).1 := by
  obtain ⟨γ,P,B,M,g,f,h⟩ := bridge v₁ t u b y
  have c := Supports.refold (U:=U) g.clean d₀
  apply renewed c h f
  intro i y j w a₀ b' e₁ e₂
  have i₀ : (layout τ).unit ⟨i,y⟩ = a₀ := Fin.ext ((c.listed.one _).symm.trans e₁)
  have j₀ : (layout τ).unit ⟨j,w⟩ = b' := Fin.ext ((c.listed.one _).symm.trans e₂)
  change _ ≤ δ.val (e a₀) (e b')
  rw [← i₀,← j₀,v₁.maps.unit,v₁.maps.unit]
  exact r₀ ⟨i,y⟩ ⟨j,w⟩

end Tuning
end NR15.Root.High
