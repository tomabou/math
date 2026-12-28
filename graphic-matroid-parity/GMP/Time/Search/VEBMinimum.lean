import GMP.Time.Search.VEBProject

/-!
# Keeping exactly the minimum outside the clusters
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

def newLow (v x : ℕ) := if v = 0 then x+1 else min v (x+1)

def forwarded (v x : ℕ) := max (v-1) x

variable {a c : ℕ → ℕ} {p h u x : ℕ} {S : Set ℕ}

theorem Head.grow (v : Head a p u S) (hx : x < u)
    (lo : c p = newLow (a p) x) (hi : c (p+1) = max (a (p+1)) (x+1)) :
    Head c p u (insert x S) := by
  constructor
  · exact fun y hy => (Set.mem_insert_iff.mp hy).elim (fun e => e.symm ▸ hx) (v.range _)
  · intro _
    rw [lo,newLow]
    split
    · simp
    next nz =>
      rcases le_total (a p) (x+1) with le|le
      · rw [min_eq_left le]; exact Set.mem_insert_of_mem x (v.low nz)
      rw [min_eq_right le]; simp
  · intro _
    rw [hi]
    rcases le_total (a (p+1)) (x+1) with le|le
    · rw [max_eq_right le]; simp
    rw [max_eq_left le]; exact Set.mem_insert_of_mem x (v.high (by omega))
  intro y hy
  rw [lo,hi,newLow]
  rcases Set.mem_insert_iff.mp hy with rfl|h
  · split <;> omega
  have := v.encloses y h
  split <;> omega

theorem Head.forwards_lt (v : Head a p u S) (nz : a p ≠ 0) (hx : x < u) :
    forwarded (a p) x < u := max_lt (v.range _ (v.low nz)) hx

theorem Head.unchanged (v : Head a p u S) (h : a p = 0 ∨ a p = x+1) :
    cut (insert x S) (newLow (a p) x) = cut S (a p) := by
  rcases h with z|e
  · rw [v.none z,z]
    ext y
    simp [cut,newLow]
    omega
  have mem := v.low (by omega)
  rw [e,Nat.add_sub_cancel] at mem
  rw [Set.insert_eq_of_mem mem,e]
  simp [newLow]

theorem Head.forwards (v : Head a p u S) (nz : a p ≠ 0) (ne : a p ≠ x+1) :
    cut (insert x S) (newLow (a p) x) = insert (forwarded (a p) x) (cut S (a p)) := by
  ext y
  simp only [cut,newLow,ite_eq_right nz,forwarded,Set.mem_insert_iff,Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [min_eq_left lt.le,max_eq_right (by omega)]
    grind
  rw [min_eq_right gt.le,max_eq_left (by omega)]
  constructor
  · rintro ⟨m,le⟩
    have z := m.resolve_left (by omega)
    have := v.encloses y z
    exact or_iff_not_imp_left.mpr fun h => ⟨z,by omega⟩
  rintro (eq|z)
  · subst y
    exact ⟨.inr (v.low nz),by omega⟩
  exact ⟨.inr z.1,by omega⟩

end GMP.Search.VEB

