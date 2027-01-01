import FastLDMI.Tier.Inventory.Renew

/-! # Semantics of the batched write with shared storage -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Inventory
open Polar Arbor Batch
noncomputable section

variable {V K U : Type} [DecidableEq V] [Fintype V]
  {C D L R : V → Prop} {Y Z : Bin V K} {d : Disk V K}
  {i j h : V} {m a b p q : ℕ}

variable {x : Deck V K} {v : Frame V K} {F : Draft V K} {r : Axis V}
    {n : ℕ} {e : V ≃ Fin n}

variable [Field K] [DecidableEq K]
    {P : Book V K} {M : Polar.Change V K} {l : ℤ}
    {s : V → K} {B : Bed V K} {u : V → Twig V K}

variable {P₁ : Book V K} {O T : Polar.Change V K}
  {z : V → ℤ} {θ : ℤ} {t : Twig V K}

theorem passive (r : Axis V) (c : h ∉ x.roots) :
    SameBank (x.part h) (x.bins h) (renew r x).val.1 := by
  rw [renew_val]
  exact mix_passive r x (rollup r x).val.1 c

theorem active (r : Axis V) (c : h ∈ x.roots) :
    SameBank (x.part h) (rollup r x).val.1 (renew r x).val.1 := by
  rw [renew_val]
  exact mix_active r x (rollup r x).val.1 c

theorem hold (r : Axis V) (y : h ∈ x.roots) (p : x.nodes h = .fork l s B u)
    (a : Stored P (x.bins h) (x.part h) h x.q M (x.nodes h))
    (d : Update (x.part h) h (x.next h) P P₁ x.q z)
    (s : Switch (x.part h) h (x.next h) M O)
    (g : LegalContact (x.part h) z x.H)
    (j : ActContact (x.part h) O T x.H) (w : θ < l) :
    Stored P₁ (renew r x).val.1 (x.part h) (x.next h) z T ((renew r x).val.2 (x.next h)) ∧
    Guard (renew r x).val.1 (x.part h) (x.next h) ((renew r x).val.2 (x.next h)) θ := by
  have k := active (x:=x) r y
  have t : (renew r x).val.2 = (rollup r x).val.2 := by rw [renew_val]
  rw [t]
  exact ⟨k.stored (rollup_stored r y p a d s g j),k.guard (rollup_guard r y p a d.center w)⟩

omit [DecidableEq K] [Fintype V] in
theorem compatible (x : Deck V K) (p : ∀ i,
    Stored P Y (x.part (x.group i)) (x.group i) x.q M (x.nodes (x.group i))) :
    Compatible x Y := by
  intro i j n
  exact ((p i).inside (i:=i) rfl n).symm

omit [DecidableEq K] [Fintype V] in
theorem cache_compatible {B : Store V K} (x : Deck V K) (p : Cache P Y All B M)
    (g : x.group = B.m) : Compatible x Y := by
  intro i j n
  rw [g]
  exact ((p.stored i trivial).inside ⟨trivial,rfl⟩ n).2.symm
end
end FastLDMI.Tier.Inventory
