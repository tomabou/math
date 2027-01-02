import NR53.RestartLimit

/-! The auxiliary addressing is restricted by the new singleton mask. The old pair addresses and the saved dormant partner map are both reused. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}

variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}

def injectName (τ : Reprice.Task (Ordinary.Name p S) n) (e : T ⊆ S) :
    Ordinary.Name p T × Bool ↪ Fin n where
  toFun t := τ.place (Sum.map id (fun j : ↥T => (⟨j.val,e j.property⟩ : ↥S)) t.1,t.2)
  inj' := by
    rintro ⟨i|i,b⟩ ⟨j|j,c⟩ w <;> have h := τ.place.injective w <;>
      simp [Sum.map] at h ⊢
    · exact h
    · exact h

def request (r p : ℕ) (z : Depot F) (v : Addr) (u : Ordinary.Answer) (y : ArchiveOut F) :
    Request F :=
  (((z.1.1.1.1.1,p,r),v,z.1.1.1.2.1,u.2),y.1,y.2.1)

theorem locates (h : Filed τ C s z) (t : Names (layout τ) v) (c : Masks u K T) (e : T ⊆ S) :
    Locates (request r p z v u y).1 ((layout τ).restrict e) (injectName τ e) :=
  ⟨h.length,rfl,rfl,t.restrict e,c.one,fun _ _ => rfl,fun _ => rfl,fun _ => h.head _⟩

end NR53.Branched.Restart
