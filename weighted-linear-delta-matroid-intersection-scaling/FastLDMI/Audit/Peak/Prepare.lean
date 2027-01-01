import FastLDMI.Blocking.Pipe.Tier.LiteAddresses
import FastLDMI.Execution.Steps.Events

/-!
# The row inventory used by the sparse peak scanner

The descending counter both prepends to the address list and writes the two
address fields of a selected slot. The starting storage is arbitrary. The
proof does not assume that it has been zero-filled.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {n k w : ℕ} {H : Finset (Fin n)}

structure Inventory (n : ℕ) where
  items : List (Fin n)
  addr : Fin n → Option (ℕ × ℕ)

def prepend (H : Finset (Fin n)) (w : ℕ) (z : Inventory n) (i : Fin n) :
    Evaluation (Inventory n) :=
  if i ∈ H then
    ⟨⟨i :: z.items,Function.update z.addr i (some (i.val / w,i.val % w))⟩,
      [.fetch,.branch,.index,.index,.store,.store,.allocate,.store,.store]⟩
  else ⟨z,[.fetch,.branch]⟩

def gather (H : Finset (Fin n)) (w : ℕ) :
    (k : ℕ) → k ≤ n → Inventory n → Evaluation (Inventory n)
  | 0, _, z => ⟨z,[.compare,.branch,.jump]⟩
  | k+1, h, z =>
    let s := prepend H w z ⟨k,h⟩
    let p := gather H w k (Nat.le_of_succ_le h) s.value
    ⟨p.value,[.compare,.branch,.index] ++ s.events ++ [.jump] ++ p.events⟩

def prepare (H : Finset (Fin n)) (w : ℕ) (old : Fin n → Option (ℕ × ℕ)) :=
  let p := gather H w n le_rfl ⟨[],old⟩
  (⟨p.value,[.load,.load,.literal,.allocate,.jump] ++ p.events⟩ : Evaluation (Inventory n))

def headKeys (h : k ≤ n) := (List.finRange k).map (Fin.castLE h)

theorem head_succ (h : k+1 ≤ n) :
    headKeys h = headKeys (Nat.le_of_succ_le h) ++ [⟨k,h⟩] := by
  unfold headKeys
  rw [List.finRange_succ_last,List.map_append,List.map_map]
  rfl

theorem list (H : Finset (Fin n)) (w : ℕ) (h : k ≤ n) (z : Inventory n) :
    (gather H w k h z).value.items =
      (headKeys h).filter (fun i => decide (i ∈ H)) ++ z.items := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [gather,head_succ,List.filter_append,List.append_assoc]
    dsimp only
    rw [ih]
    by_cases t : (⟨k,h⟩ : Fin n) ∈ H <;> simp [prepend,t]

def Stored (w : ℕ) (z : Inventory n) :=
  ∀ i ∈ z.items, z.addr i = some (i.val / w,i.val % w)

theorem Stored.one {z : Inventory n} (ok : Stored w z)
    (H : Finset (Fin n)) (i : Fin n) : Stored w (prepend H w z i).value := by
  unfold prepend
  split
  · intro j h
    by_cases a : j = i
    · subst j; simp
    exact (Function.update_of_ne a _ _).trans (ok j ((List.mem_cons.mp h).resolve_left a))
  exact ok

theorem Stored.all {z : Inventory n} (ok : Stored w z)
    (H : Finset (Fin n)) (h : k ≤ n) : Stored w (gather H w k h z).value := by
  induction k generalizing z with
  | zero => exact ok
  | succ k ih =>
    rw [gather]
    exact ih (ok.one H _) _

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
