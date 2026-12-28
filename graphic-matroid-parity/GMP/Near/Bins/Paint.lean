import GMP.Near.Bins.Fill

/-!
# Applying individualization marks

One pass over the newly constructed references suffices. Marks
for direct and unused slots are directed to the dummy entry.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Mask := Array Bool

def flag (a : Mask) (i : ℕ) := a[i]?.getD false

def paint (i : ℕ) (q : Queue) (a : Mask) :=
  Cost.bind (Cost.read q i (0,0)) fun v => Cost.write a v.2 true

def update (z : Queue × Mask) : Run Mask :=
  Cost.bind (Cost.size z.1) fun n => loop n (fun i => paint i z.1) z.2

theorem checkedPaint : Checked Bit (fun z : ℕ × Queue × Mask =>
    keep z.2.1 (paint z.1 z.2.1 z.2.2)) :=
  .bind (.read (.pair .index .index) (.fst (.snd .arg)) (.fst .arg)
    (.lit (.pair .index .index) (0,0)))
    (.update .bit (.comp .fst .snd) (.snd (.snd .arg)) (.lit .bit true))

theorem checkedUpdate : Checked Bit (fun z => keep z.1 (update z)) := by
  have pre : Move Bit (fun z : ℕ × (Queue × ℕ) × Mask =>
      (z.2.1.2,z.1,z.2.1.1,z.2.2)) := by certify_cost
  have post : Move Bit (fun z : ℕ × Queue × Mask => ((z.2.1,z.1),z.2.2)) := by certify_cost
  have rotate : Move Bit (fun z : (Queue × Mask) × ℕ => ((z.1.1,z.2),z.1.2)) := by
    certify_cost
  have step := Checked.output (.input pre (.frame checkedPaint)) post
  have run := checkedLoop (n := fun z : Queue × ℕ => z.2)
    (body := fun i z => paint i z.1) (.snd .arg) step
  exact .bind (.size (.fst .arg)) (.input rotate (.output run (.split .fst .arg)))

def Applied (q : Queue) (a : Mask) (n : ℕ) (b : Mask) :=
  b.size = a.size ∧ ∀ i < a.size,
    flag b i = true ↔ flag a i = true ∨ ∃ j < n, (locate q j).2 = i

variable {q : Queue} {a b : Mask} {n i j : ℕ}

theorem add_flag (a : Mask) (hi : i < a.size) (j : ℕ) :
    flag (a.setIfInBounds j true) i = true ↔ flag a i = true ∨ j = i := by
  by_cases eq : j = i
  · subst j; simp [flag,hi]
  simp [flag,eq]

theorem Applied.next (h : Applied q a n b) : Applied q a (n+1) (paint n q b).1 := by
  refine ⟨Array.size_setIfInBounds.trans h.1,?_⟩
  intro i hi
  change flag (b.setIfInBounds (locate q n).2 true) i = true ↔ _
  rw [add_flag b (hi.trans_eq h.1.symm),h.2 i hi]
  constructor
  · rintro ((old|⟨j,lt,eq⟩)|last)
    · exact .inl old
    · exact .inr ⟨j,Nat.lt_succ_of_lt lt,eq⟩
    exact .inr ⟨n,Nat.lt_succ_self _,last⟩
  rintro (old|⟨j,lt,eq⟩)
  · exact .inl (.inl old)
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl | small
  · exact .inr eq
  exact .inl (.inr ⟨j,small,eq⟩)

theorem update_spec (q : Queue) (a : Mask) :
    Applied q a q.size (update (q,a)).1 ∧ (update (q,a)).2 ≤ 3+5*q.size := by
  have start : Applied q a 0 a := ⟨rfl,by simp⟩
  have step (i) (_ : i < q.size) b (h : Applied q a i b) :
      Applied q a (i+1) (paint i q b).1 ∧ (paint i q b).2 ≤ 3 :=
    ⟨h.next,le_rfl⟩
  obtain ⟨done,pay⟩ := loop_bound (Applied q a) start step
  simp only [update,Cost.size,Cost.bind]
  exact ⟨done,by omega⟩

end GMP.Near.Bins
