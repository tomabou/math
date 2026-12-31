import NR53.RecoveryLabels
import NR53.GrebeEmpty

/-! W.9. A direction at a virtual leaf is a pair consisting of the current pin and the selected partner. The partner's own axis ID uniquely names this operation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Recover.Virtual
open Matrix Finset Module Skew Substitute Substitute.Pool NR53.Recovery
variable {F : Type} [Field F] {N p : ℕ} {π σ : Fin N → ℤ} {i j : Fin N}
  {L U : Set (Fin N)} {w b : ℤ} {z : Fin N → F}
  {x y : Ext F (Fin N → F)} {D : Finset (Fin (p+N))}

def tag (p : ℕ) (i : Fin N) : Fin (p+N) := ⟨p+i.val,by omega⟩
def block (p : ℕ) (L : Set (Fin N)) := tag p '' L

def tagged (F : Type) [Field F] (p : ℕ) (π σ : Fin N → ℤ) (j : Fin N)
    (L : Set (Fin N)) : Tagged F (Fin N) (Fin (p+N)) :=
  fun D w b x y => (D = ∅ ∧ w = 0 ∧ b = 0 ∧ x = 1 ∧ y = 1) ∨
    ∃ i ∈ L, i ≠ j ∧ D = {tag p i} ∧ w = π i + π j ∧ b = σ i + σ j ∧
      x = basisElt F i * basisElt F j ∧ y = x

theorem empty : tagged F p π σ j L ∅ 0 0 1 1 :=
  Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem unit : UnitAtEmpty (tagged F p π σ j L) := by
  rintro _ _ _ _ (⟨_,_,_,_,v⟩|⟨_,_,_,e,_⟩)
  · exact v
  simp at e

/-! W.9. Forgetting the tag exactly recovers the identity leaf. Tags from disjoint leaves are disjoint and carry the signed pair costs. -/
theorem tag_inj (p N : ℕ) : Function.Injective (tag p (N:=N)) := by
  intro i j e
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

theorem forget_tagged (p : ℕ) :
    forget (tagged F p π σ j L) = leaf F π σ j L := by
  funext w b x y
  apply propext
  constructor
  · rintro ⟨D,⟨_,v⟩|⟨i,d,u,_,e⟩⟩
    · exact Or.inl v
    exact Or.inr ⟨i,d,u,e⟩
  rintro (v|⟨i,d,u,e⟩)
  · exact ⟨∅,Or.inl ⟨rfl,v⟩⟩
  exact ⟨_,Or.inr ⟨i,d,u,rfl,e⟩⟩

theorem priced {t : Fin (p+N) → ℤ}
    (q : ∀ i ∈ L, i ≠ j → t (tag p i) = π i + π j) :
    Priced (tagged F p π σ j L) (block p L) t := by
  rintro _ _ _ _ _ (⟨rfl,rfl,_⟩|⟨i,h,v,rfl,rfl,_⟩)
  · simp
  rw [sum_singleton,q i h v]
  refine ⟨?_,rfl⟩
  intro a e
  obtain rfl := mem_singleton.mp e
  exact ⟨i,h,rfl⟩

end NR53.Wedge.Recover.Virtual
