import GMP.Ownership.Live

/-!
# What moves in a cell access

A scalar read can use a duplicated read view. A scalar edit selects a
single owned table and may retain other data. The table's own name is
absent from the retained context. These statements include the exact
payloads and scalar logs on the arrays actually supplied to the rules.
-/

namespace GMP.Execution.Ownership

open Bundle Layout ScalarTrace

variable {F X Y W : Type} {a : Layout F X} {b : Layout F W}
    {d : Format F false Y} {x : X} {s : Bank}

theorem plain_rows {r : Bundle} {v : Array Y}
    (h : Rows (Fits (plain d)) v r) : Blank r := by
  apply all_empty
  intro i
  by_cases lt : i < v.size
  · exact (plain_iff d _ _).mp (h.cell i lt)
  rw [h.past _ (Nat.le_of_not_lt lt)]
  exact blank_empty

/-- The selected owner occurs once in the incoming state. It cannot
also survive in the retained component. This uses neither array
extensionality nor a bound on the number of nested references. -/
theorem separated {v : Transfer F X (W × Array Y)}
    (m : Moves v a (.pair b (.table (plain d)))) (ok : a.Fits x s.owners)
    (hs : s.Unique) :
    let t := route v s.owners
    ∃ j r, t.right = .header j r ∧ Blank r ∧
      count j t.left = 0 ∧ count j s.owners = 1 := by
  let t := route v s.owners
  obtain ⟨j,r,e,h⟩ := (m.fits ok).right
  have empty := plain_rows h
  have one : count j t.right = 1 := by
    change t.right = _ at e
    rw [e,count,ite_eq_left rfl,empty,Nat.add_zero]
  have le := (route_count v j s.owners)
  change count j t ≤ _ at le
  have bound := hs j
  have parts := split_count j t
  have balance : count j t.left = 0 ∧ count j s.owners = 1 := by
    unfold issued at bound
    split at bound <;> omega
  exact ⟨j,r,e,empty,balance⟩

variable [Field F] [DecidableEq F]

theorem scalar_read {v : ReadView F X (Array Y)} (i : ReadView F X ℕ)
    (fallback : ReadView F X Y) (m : ViewAt v a (.table (plain d)))
    (ok : a.Fits x s.owners) :
    (ScalarTerm.read d v i fallback).eval x =
      ((v.run x)[i.run x]?.getD (fallback.run x),List.replicate d.width .load) ∧
    ∃ j r, borrow v s.owners = .header j r ∧ Blank r := by
  obtain ⟨k,r,e,h⟩ := m.fits ok
  exact ⟨d.access_eq _ _,k,r,e,plain_rows h⟩

theorem scalar_update {v : Transfer F X (W × Array Y)}
    (i : ReadView F X ℕ) (y : ReadView F X Y)
    (m : Moves v a (.pair b (.table (plain d)))) (ok : a.Fits x s.owners) (hs : s.Unique) :
    let t := run (.update d v i y) x s
    t.result = (((v.run x).1,(v.run x).2.setIfInBounds (i.run x) (y.run x)),
      List.replicate d.width .store) ∧
    ∃ j r, t.bank.owners.right = .header j r ∧ Blank r ∧
      count j t.bank.owners.left = 0 ∧ count j s.owners = 1 := by
  refine ⟨?_,separated m ok hs⟩
  simp only [run,ScalarTrace.set,Format.access_eq,post]

theorem scalar_store (d : Format F false Y) (v : Transfer F X (Array Y))
    (i : ReadView F X ℕ) (y : ReadView F X Y) (x : X) (s : Bank) :
    run (.store d v i y) x s =
      ⟨((v.run x).setIfInBounds (i.run x) (y.run x),List.replicate d.width .store),
        s.as (route v s.owners)⟩ := by
  simp only [run,ScalarTrace.set,Format.access_eq]

/-- The occupied prefix ends just before the new row. No live name is
lost at the append address. Only the incoming record is stored. -/
theorem owned_append (e : Format F true Y) {p : Layout F Y} {u : Bundle}
    {v : Array Y} (h : Fits (.table p) v u) (y : Y) (t : Bundle) (k : ℕ) :
    let z := run (.append e) (v,y) ⟨.pair u t,k⟩
    z.result = (v.push y,.load :: (List.replicate e.width .store ++ [.arithmetic,.store])) ∧
      ∀ i, count i z.bank.owners = count i u + count i t := by
  refine ⟨?_,fun i => h.append_count i t⟩
  simp only [run,ScalarTrace.extend,Format.access_eq]

/-- The descriptor swap preserves multiplicities on hits and misses.
Both costs count the length load, comparison and branch first. -/
theorem owned_exchange (e : Format F true Y) (v : Array Y) (i : ℕ) (y : Y)
    (l r : Bundle) (k : ℕ) :
    let z := run (.exchange e) (i,v,y) ⟨.pair .empty (.pair l r),k⟩
    z.result.2 = .load :: .compare :: .guard ::
      (if i < v.size then List.replicate e.width .load ++ List.replicate e.width .store
       else []) ∧
      ∀ j, count j z.bank.owners = count j l + count j r := by
  refine ⟨?_,fun j => exchange_count j i v.size l r⟩
  simp only [run,ScalarTrace.replace,Format.access_eq]
  split <;> rfl

end GMP.Execution.Ownership
