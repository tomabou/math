import FastLDMI.Execution.Rows.Access

/-! # A simultaneous result and time simulation at a column -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

variable {V A : Type} [DecidableEq V] {v : Axis V} {n : ℕ}

/-- An address can be interpreted directly, at the original time and
with the same next table. The same address serves every possible payload.
In particular, the preceding update may have written the cell just read. -/
def Serves (v : Axis V) (n : ℕ) : Prop :=
  ∃ j : Fin (v.len+1), j.val = n ∧
  ∀ (A : Type) (g : Index V A) (i : V),
    get (limit v g) i j = Slate.find g i n ∧
    ∀ x, (set (limit v g) i j x).val = limit v (Slate.record g i n x).val ∧
          (set (limit v g) i j x).time = (Slate.record g i n x).time

theorem serves_iff : Serves v n ↔ n ≤ v.len := by
  constructor
  · rintro ⟨j,rfl,_⟩
    exact Nat.le_of_lt_succ j.isLt
  · intro b
    let j : Fin (v.len+1) := ⟨n,Nat.lt_succ_of_le b⟩
    exact ⟨j,rfl,fun A g i => ⟨get_exact g i j,set_exact g i j⟩⟩

variable [Fintype V]

theorem size_ok (v : Axis V) (c : Finset V) : Serves v c.card := by
  rw [serves_iff,Axis.length_eq]
  exact Finset.card_le_univ c

end
end FastLDMI.Global.Slate.Rows

