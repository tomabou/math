import NR53.RestartSubset
import NR53.RestartRange
import NR53.LedgerAt

/-! New physical indices retain each pair and precisely the two axes of every surviving singleton. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Finset Matrix Skew Ordinary Phys
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n r p : ℕ} {S T : Selection r}
  {w : Fin p → ℤ} {J : Selection p} {v : Addr} {head : Mem ℕ} {bits : Mem Bool}
  {τ : Reprice.Task (Name p S) n} {z : Labels}
  {b : Mem Bool} {e : Fin (z.width b) ↪ Fin n}
  {τ' : Reprice.Task (Name p T) (z.width b)} {sub : T ⊆ S}

def keepBoth (n p r : ℕ) (v : Addr) (head : Mem ℕ) (bits : Mem Bool) : Labels :=
  ((n,p,r),v,head,bits)

structure Reindexed (τ : Reprice.Task (Name p S) n) (sub : T ⊆ S)
    (z : Labels) (b : Mem Bool) (e : Fin (z.width b) ↪ Fin n)
    (τ' : Reprice.Task (Name p T) (z.width b)) : Prop where
  address : Assign (z.ids b) e (fun i => b i.val)
  same : ∀ i, e (τ'.place i) = injectName τ sub i
  pair : Maps τ' ((layout τ).restrict sub) e
  key : Names (layout τ') (z.output b)
  real : ∀ i : Fin (z.width b), (z.output b).2.1 i.val = (Recording.label τ' i).val

theorem reindex_both (sub : T ⊆ S) (names : Names (layout τ) v)
    (gate : ∀ j : ↥S, head (τ.fst (.inr j)).val = (τ.snd (.inr j)).val)
    (live : ∀ i : Fin r, bits i.val = true ↔ i ∈ T) (b : Mem Bool) (w : Fin p → ℤ)
    (J : Selection p) :
    ∃ e τ', Reindexed τ sub (keepBoth n p r v head bits) b e τ' ∧
      ∀ i, τ'.toll (.inl i) = pairFee J w i := by
  have u : Locates (keepBoth n p r v head bits) ((layout τ).restrict sub) (injectName τ sub) :=
    ⟨rfl,rfl,rfl,names.restrict sub,live,fun _ _ => rfl,fun _ => rfl,fun _ => gate _⟩
  obtain ⟨e,y,f⟩ := u.inside b
  obtain ⟨τ',g,fee⟩ := renamed w J f
  exact ⟨e,τ',⟨y,g,u.maps g,u.names y g,u.heads y g⟩,fee⟩

/-! Transport real pairs, labels and visible tickets through the exact embedding used by the program. -/
section

theorem injectName_eq (v : Name p T × Bool) :
    injectName τ sub v =
      τ.place (Sum.map id (fun j : ↥T => (⟨j.val,sub j.property⟩ : ↥S)) v.1,v.2) := rfl

namespace Reindexed
variable (h : Reindexed τ sub z b e τ')
include h

theorem range : realm τ ⊆ Set.range e := by
  rintro _ ⟨i,rfl⟩
  exact ⟨_,h.pair.pair i⟩

theorem axes : e ⁻¹' realm τ = realm τ' := h.pair.real

theorem label (i : Fin (z.width b)) :
    e (Recording.label τ' i) = Recording.label τ (e i) := by
  obtain ⟨⟨a,d⟩,rfl⟩ := τ'.place.surjective i
  rw [Recording.label,show τ'.name (τ'.place (a,d)) = a by simp [Reprice.Task.name]]
  change e (τ'.place (a,true)) = _
  rw [h.same,h.same]
  cases a <;> simp [injectName_eq,Recording.label,Reprice.Task.name,Reprice.Task.snd]

end Reindexed

end

/-! The restored auxiliary indicator is computed by the same four scans used for the reindexing. -/
theorem Reindexed.signal (h : Reindexed τ sub z b e τ')
    (loc : Locates z ((layout τ).restrict sub) (injectName τ sub)) :
    Marks τ' (z.signal F b) :=
  loc.mark h.address h.same

theorem Reindexed.light (h : Reindexed τ sub z b e τ')
    (v : ∀ i : ↥T, b (Units τ ⟨i.val,sub i.property⟩).val = true)
    (j : ↥T) : (Units τ' j).val < (z.ids b).1.2 := by
  apply (h.address.row _).mpr
  change b (e (τ'.place (.inr j,false))).val = true
  rw [h.same]
  exact v _

theorem Reindexed.gates (h : Reindexed τ sub z b e τ') (j : ↥T) :
    e (gate τ' j) = gate τ ⟨j.val,sub j.property⟩ :=
  h.same (.inr j,true)

end NR53.Branched.Restart
