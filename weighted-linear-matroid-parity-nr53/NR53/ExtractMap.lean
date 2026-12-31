import NR53.ExtractUnits
import NR53.ExtractGain

/-! A permutation of the remaining ordinary singletons preserves cardinalities and identifies every surviving and consumed position. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack
namespace Extract
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N}
variable {r : ℕ} {L T : Selection r} {V : Selection x.r}
  {e : ↥L ≃ ↥(loose x.r x.k)} {u : ↥L → Fin N}

def carry {r s : ℕ} {L : Selection r} {R : Selection s}
    (e : ↥L ≃ ↥R) (T : Selection r) : Selection s :=
  (univ.filter (fun i : ↥L => i.val ∈ T)).image (fun i => (e i).val)

section
variable {s : ℕ} {R : Selection s} {e : ↥L ≃ ↥R} {j : Fin s}

theorem carry_iff : j ∈ carry e T ↔ ∃ i : ↥L, i.val ∈ T ∧ (e i).val = j := by simp [carry]

theorem carry_sub : carry e T ⊆ R := by
  intro j v
  obtain ⟨i,_,rfl⟩ := carry_iff.mp v
  exact (e i).property

theorem carry_mem (i : ↥L) : (e i).val ∈ carry e T ↔ i.val ∈ T := by
  rw [carry_iff]
  exact ⟨fun ⟨j,t,b⟩ => e.injective (Subtype.ext b) ▸ t,fun t => ⟨_,t,rfl⟩⟩

theorem carry_count (m : T ⊆ L) : (carry e T).card = T.card := by
  let X := univ.filter (fun i : ↥L => i.val ∈ T)
  have h : X.image Subtype.val = T := by
    ext i
    exact ⟨fun v => by obtain ⟨j,t,rfl⟩ := mem_image.mp v;exact (mem_filter.mp t).2,
      fun v => mem_image.mpr ⟨⟨i,m v⟩,mem_filter.mpr ⟨mem_univ _,v⟩,rfl⟩⟩
  change (X.image _).card = T.card
  rw [card_image_of_injective X (show Function.Injective (fun i => (e i).val) from Subtype.val_injective.comp e.injective),
    ← card_image_of_injective X Subtype.val_injective,h]

end

end Extract
end NR53.Recovery
