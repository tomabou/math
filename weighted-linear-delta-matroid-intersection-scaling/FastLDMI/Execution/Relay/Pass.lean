import FastLDMI.Execution.Relay.At

/-! # Both computed tables and the precise 38 per address -/

namespace FastLDMI.Gliding.Columns
open DTree MM Motion Star Scan Polar Bundle Arbor
noncomputable section
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 2100
set_option maxRecDepth 2800

variable {V A : Type} [DecidableEq V]

theorem present (v : Index V) (p : V → Run V A) (i : V) :
    ((cells p v.list).value i).isSome = true := by
  rw [access p i (v.contains i)]
  rfl

/-- The type change forgets the blank tag, using a proof for the
existing array. It does not copy the cells. -/
def pass (v : Index V) (p : V → Run V A) : Run V (V → A) :=
  let a := cells p v.list
  ⟨fun i => (a.value i).get (present v p i),a.log⟩

theorem pass_get (v : Index V) (p : V → Run V A) (i : V) :
    (pass v p).value i = (p i).value := by
  change ((cells p v.list).value i).get _ = _
  exact Option.get_of_eq_some _ (access p i (v.contains i))

theorem pass_once (v : Index V) (p : V → Run V A)
    (h : ∀ i, (p i).log.filterMap written = []) (i : V) :
    ((pass v p).log.filterMap written).count i = 1 := by
  change ((cells p v.list).log.filterMap written).count i = 1
  rw [stores p h,List.count_reverse]
  exact List.count_eq_one_of_mem v.nodup (v.contains i)

variable {K : Type} (v : Index V) (d : Desk (H V) K) (e : Gliding.Bank (H V) K)
  (t : Finset V)

theorem written_both (i : V) :
    ((pass v (readGroup d e)).log.filterMap written).count i = 1 ∧
    ((pass v (readMode d e t)).log.filterMap written).count i = 1 :=
  ⟨pass_once v _ (group_clean d e) i,pass_once v _ (mode_clean d e t) i⟩

theorem pass_cost :
    (pass v (readGroup d e)).log.length + (pass v (readMode d e t)).log.length =
      8 + 38 * v.len := by
  simp only [pass,cell_fee _ (group_fee d e),cell_fee _ (mode_fee d e t),Index.len]
  omega

end
end FastLDMI.Gliding.Columns

