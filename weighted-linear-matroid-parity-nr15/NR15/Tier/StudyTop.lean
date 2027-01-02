import NR15.Tier.StudyVacuum
import NR15.Flag.OrderedCrownBlack
/-! The stars seen by the final test are precisely the
nonblank slots of the top-level physical ledgers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Top
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root.DNS.Spine (Stars)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Q : H → Tagged F (Fin N) L} {x : Cabinet F}
  {d : H → Ledger F N L}

variable [Fintype H] [DecidableEq H] [Fintype U]
  (valid : Crown.Valid d R x Q)
  (c : Calendar A τ f pay (Front.paint N x.1.1) R (evalAt N x.1.1.1.2)
    (Front.piles N x) P Set.univ Q)

abbrev indices (H : Type) := ↥(Set.univ : Set H)
abbrev empty (d : H → Ledger F N L) := fun i : indices H => (none : (d i.val).Slot)
abbrev moves (d : H → Ledger F N L) := fun i : indices H => (d i.val).slides
abbrev groups (d : H → Ledger F N L) := fun i : indices H => (d i.val).issues
abbrev order (d : H → Ledger F N L) := fun i : indices H => place (d i.val).n
def tip (d : H → Ledger F N L) (i : Flag.Ordered.All (empty d)) : Crown.Cells d :=
  ⟨i.1.val,i.2.val⟩

theorem tip_inj (d : H → Ledger F N L) : Function.Injective (tip d) := by
  rintro ⟨i,y⟩ ⟨j,z⟩ e
  have h : i = j := Subtype.ext (congrArg Sigma.fst e)
  subst j
  have u : y.val = z.val := eq_of_heq (Sigma.mk.inj e).2
  rw [Subtype.ext u]

include valid c

theorem positive (k : H) : 0 < (d k).n := by
  rw [Ledger.length (c.data.saved.shape c.data.odd) c.labels.1.forgetful (valid k).1]
  obtain ⟨i,rfl⟩ := R.exists_tip k
  exact Finset.card_pos.mpr ⟨R.tip i,by simp [Ledger.arms,R.diff i]⟩

theorem atlas : TF.Atlas (owner (empty d)) (Crown.owner d) (tip d)
    R.hub (vector (empty d) (moves d)) (Crown.coords d R) := by
  refine ⟨⟨fun _ => rfl,?_,tip_inj d,?_,?_⟩,fun _ => rfl,?_⟩
  · intro i e
    exact i.2.prop (eq_of_heq (Sigma.mk.inj e).2)
  · intro i j
    exact ⟨fun e => congrArg Sigma.fst e,fun e =>
      congrArg (fun k : H => (⟨k,none⟩ : Crown.Cells d)) e⟩
  · rintro ⟨k,_|j⟩
    · exact ⟨⟨⟨k,trivial⟩,some ⟨0,positive valid c k⟩,by simp [empty]⟩,.inr rfl⟩
    exact ⟨⟨⟨k,trivial⟩,some j,by simp [empty]⟩,.inl rfl⟩
  · rintro ⟨i,_|j,t⟩
    · exact False.elim (t rfl)
    rfl

end NR15.Tier.Study.Top
