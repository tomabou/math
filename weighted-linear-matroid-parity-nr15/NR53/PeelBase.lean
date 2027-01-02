import NR53.PeelClosed
import NR53.PeelTest

/-! The form with all pair towers removed is a valid physical exchange matrix for the very same original input and the same completed basis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Spin.Fold
variable {xs : List (Slip F (Fin n))} {β : Spin.Structure (Fin n)}
  {B₀ E₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

theorem Rates.remove_pairs (u : Rates a J w L π) (d : Aligned a α)
    (g : Ledger xs α π q s P₀ A₀) : Rates a J w L (posted xs π) := by
  constructor
  · intro i
    refine (g.pair_sum (d.closed {i}) ?_ ?_).trans (u.pair i)
    · intro k
      rw [a.real]
      constructor
      · rintro ⟨j,h,b,rfl⟩
        obtain rfl := mem_singleton.mp h
        cases b <;> simp
      rintro (rfl|rfl)
      · exact ⟨_,mem_singleton_self i,false,rfl⟩
      exact ⟨_,mem_singleton_self i,true,rfl⟩
    intro e
    exact Bool.false_ne_true (congrArg Prod.snd (a.pair e))
  intro i
  have b : a.unit i ∉ α.zone := by
    rw [d.zone]
    rintro ⟨j,e⟩
    exact a.apart j i e
  rw [posted,no_change g.under b,add_zero,u.solo]

theorem BaseForm.remove_pairs (u : BaseForm A J S a (Spin.physical (Spin.forestForm H₀ A₀)))
    (d : Aligned a α) (g : Ledger xs α π q s P₀ A₀)
    (r : Ledger (broad xs) β (posted xs π) q s P₀ B₀)
    (t : PairProduct (twos xs) E₀) (e : A₀ = E₀.trans B₀) :
    BaseForm A J S a (Spin.physical (Spin.forestForm H₀ B₀)) := by
  refine ⟨u.basis,(Spin.forestForm H₀ B₀).table_alt _,?_⟩
  intro V T l
  have h : Whole (twos xs) (a.used V T) := g.whole (d.closed V) (d.separate T)
  have y := t.same_test (A:=H₀) h (a.fresh V T) e g.clean.built.operator r.clean.built.operator
    g.clean.built.confined.one r.clean.built.confined.one
  rw [Layout.corners,Layout.corners] at y
  exact y.symm.trans (u.test V T l)

end NR53.Branched
