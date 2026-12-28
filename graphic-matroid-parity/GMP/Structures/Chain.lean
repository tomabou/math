import GMP.Structures.Rings

/-!
# Ordered traversal of circular groups

Successive positions of a list encode all edges of a directed chain.
Closing the chain at a separate header makes a bucket. All unaffected
positions keep their outgoing links under splicing and detachment.
-/

namespace GMP.Structures.Rings

def Chain (σ : Equiv.Perm ℕ) (u : ℕ) : List ℕ → ℕ → Prop
  | [], z => σ u = z
  | x::xs, z => σ u = x ∧ Chain σ x xs z

abbrev Circular (σ : Equiv.Perm ℕ) (h : ℕ) (xs : List ℕ) := Chain σ h xs h

variable {σ τ : Equiv.Perm ℕ} {u v x z : ℕ} {xs l r : List ℕ}

theorem Chain.transfer (c : Chain σ u xs z) (head : τ v = σ u)
    (tail : ∀ i ∈ xs, τ i = σ i) : Chain τ v xs z := by
  induction xs generalizing u v with
  | nil => exact head.trans c
  | cons a t ih =>
    exact ⟨head.trans c.1,ih c.2 (tail a List.mem_cons_self)
      (fun i hi => tail i (List.mem_cons_of_mem _ hi))⟩

theorem Chain.successor (c : Chain σ u xs z) (hx : x ∈ u::xs) :
    σ x ∈ xs ∨ σ x = z := by
  induction xs generalizing u with
  | nil =>
    simp only [List.mem_singleton] at hx
    subst x
    exact Or.inr c
  | cons a s ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact Or.inl (List.mem_cons.mpr (Or.inl c.1))
    exact (ih c.2 h).imp_left (List.mem_cons_of_mem _)

theorem Chain.predecessor (c : Chain σ u xs z) (hx : x ∈ xs) :
    σ.symm x ∈ u::xs := by
  induction xs generalizing u with
  | nil => contradiction
  | cons a s ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact List.mem_cons.mpr (.inl (by rw [← c.1,Equiv.symm_apply_apply]))
    · exact List.mem_cons_of_mem _ (ih c.2 h)

theorem relink_left (σ : Equiv.Perm ℕ) (u x : ℕ) :
    relink σ u x u = σ x := by simp [relink]

theorem relink_right (σ : Equiv.Perm ℕ) (u x : ℕ) :
    relink σ u x x = σ u := by simp [relink]

theorem relink_other (hu : v ≠ u) (hx : v ≠ x) :
    relink σ u x v = σ v := by simp [relink,Equiv.swap_apply_of_ne_of_ne hu hx]

theorem isolate (σ : Equiv.Perm ℕ) (x : ℕ) :
    relink σ (σ.symm x) x x = x := by rw [relink_right,Equiv.apply_symm_apply]

theorem removed_ne (h : σ u ≠ x) (ne : u ≠ x) :
    relink σ (σ.symm x) x u = σ u := by
  apply relink_other _ ne
  intro e
  apply h
  rw [e,Equiv.apply_symm_apply]

theorem Chain.insert (c : Chain σ u xs z) (old : σ x = x)
    (hu : u ∉ xs) (hx : x ∉ xs) :
    Chain (relink σ u x) u (x::xs) z := by
  refine ⟨(relink_left _ _ _).trans old, c.transfer (relink_right _ _ _) ?_⟩
  intro i hi
  exact relink_other (fun e => hu (e ▸ hi)) (fun e => hx (e ▸ hi))

theorem Chain.remove (c : Chain σ u (l++x::r) z) (nd : (u::(l++x::r)).Nodup) :
    Chain (relink σ (σ.symm x) x) u (l++r) z := by
  induction l generalizing u with
  | nil =>
    simp only [List.nil_append,Chain] at c
    simp only [List.nil_append,List.nodup_cons,List.mem_cons,not_or] at nd
    have eq : σ.symm x = u := by rw [← c.1,Equiv.symm_apply_apply]
    rw [eq]
    apply c.2.transfer (relink_left _ _ _)
    intro i hi
    exact relink_other (fun e => nd.1.2 (e ▸ hi)) (fun e => nd.2.1 (e ▸ hi))
  | cons a l ih =>
    rw [List.cons_append] at c
    rw [List.cons_append,List.nodup_cons] at nd
    have au : u ≠ x := by
      intro h
      apply nd.1
      simp [h]
    have ax : a ≠ x := by
      intro h
      apply (List.nodup_cons.mp nd.2).1
      simp [h]
    exact ⟨(removed_ne (show σ u ≠ x from c.1 ▸ ax) au).trans c.1,ih c.2 nd.2⟩

theorem Chain.untouched (c : Chain σ u xs z) (absent : x ∉ u::xs) (ne : x ≠ z) :
    Chain (relink σ (σ.symm x) x) u xs z := by
  have eq (i : ℕ) (hi : i ∈ u::xs) : relink σ (σ.symm x) x i = σ i := by
    refine removed_ne ?_ (fun e : i = x => absent (e ▸ hi))
    have h := c.successor hi
    intro e
    rw [e] at h
    exact absent (List.mem_cons_of_mem _ (h.resolve_right ne))
  exact c.transfer (eq u List.mem_cons_self) (fun i hi => eq i (List.mem_cons_of_mem _ hi))

end GMP.Structures.Rings
