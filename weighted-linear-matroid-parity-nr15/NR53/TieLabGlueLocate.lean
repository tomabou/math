import NR53.TieLabGlueFinal

/-! Recompute serial numbers by counting sort on the axes retained by an ordinary restart. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Shrink F}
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
variable {z : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}
open Nested Restitch
open Rescan.Renew
variable [NeZero n]

namespace Placed

theorem ranked (z₀ : Placed τ a e x v c)
    (h : Archived a α q x.2.1 true x.2.2)
    (b : Glue.Ranked n x.2.1 x.2.2) :
    Numbered (clean (arrange x v c)).1 (clean (arrange x v c)).1.width (newOrder n x) := by
  have r : (arrange x v c).1.width = m := z₀.assigned.size
  rw [show (clean (arrange x v c)).1.width = m from r]
  refine ⟨z₀.labels.1,_,Glue.project b (Glue.coveredArchive h) (e:=e)
    z₀.assigned.slots (z₀.maps.includes h.sites) ?_,z₀.labels.2⟩
  intro i u
  have y : i ∈ realm τ := by
    rw [← z₀.maps.real]
    rw [h.sites.zone] at u
    exact u
  have p₀ := fees_read (x:=(arrange x v c).1) z₀.mark r
  change leafFees m (cleanFile (arrange x v c).1 c).table i = _
  rw [p₀,maskFee,ite_eq_right (real_active τ y)]
  change leafFees m x.table i = _
  rw [z₀.assigned.fees];rfl

end Placed

/-! Bind the counting sort to the rebuilt physical request. -/
theorem Locates.ranked (u : Locates z.1 a f₀)
    (lit : ∀ j, z.2.1.1.2.1 (a.unit j).val = true)
    (gray : ∃ b, ∀ j : ↥S, z.2.1.1.2.1 (f₀ (.inr j,true)).val = b)
    (h : Archived a α q z.2.1 true z.2.2)
    (b : Glue.Ranked n z.2.1 z.2.2) :
    Numbered (clean (package (copy z))).1 (clean (package (copy z))).1.width (serial z) := by
  obtain ⟨m,τ,e,t,_⟩ := u.place lit gray (fun _ => 0) ∅
  rw [serial,u.size]
  exact t.ranked h b

end NR53.Branched.Restart
