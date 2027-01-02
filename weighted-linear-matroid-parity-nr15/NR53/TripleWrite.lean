import NR53.CoordPivot

/-! Scatter three scalar values for each visited axis. Membership
of the tape is used in the proof and is never tested by the code. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
variable {F : Type} {G K : Grid F} {p : Pin} {b i j u v : ℕ} {l : Ids}

def ink (G : Grid F) (i j : ℕ) (v : F) : Grid F :=
  store G i (store (G i) j v)

def crossAt (p : Pin) (u v : ℕ) : ℕ × ℕ := if p.2.2 then (u,v) else (v,u)

def imprint (p : Pin) (K G : Grid F) (u v : ℕ) :=
  let z := crossAt p u v
  ink G z.1 z.2 (K z.1 z.2)

def triple (p : Pin) (b : ℕ) (K G : Grid F) (u : ℕ) :=
  let L := imprint p K G u p.2.1.1
  let R := imprint p K L u p.1.2
  imprint p K R u b

def covered (p : Pin) (b u i j : ℕ) :=
  (i,j) = crossAt p u p.2.1.1 ∨ (i,j) = crossAt p u p.1.2 ∨ (i,j) = crossAt p u b

def visits (l : Ids) (i : ℕ) := ∃ k < l.1, l.2 k = i

def printAll (p : Pin) (b : ℕ) (K G : Grid F) (l : Ids) :=
  Tape.fold (triple p b K) G (Tape.push l p.2.1.2)

theorem imprint_right (h : G i j = K i j ∨ (i,j) = crossAt p u v) :
    imprint p K G u v i j = K i j := by
  by_cases e : (i,j) = crossAt p u v
  · have a := congrArg Prod.fst e
    have d := congrArg Prod.snd e
    change i = _ at a
    change j = _ at d
    simp [imprint,ink,store,← a,← d]
  have eq := h.resolve_right e
  have ne : i ≠ (crossAt p u v).1 ∨ j ≠ (crossAt p u v).2 :=
    or_iff_not_imp_left.mpr (fun x y => e (Prod.ext (not_not.mp x) y))
  simp only [imprint,ink,store]
  split
  · simp only [store]; split <;> grind
  · exact eq

theorem triple_right (h : G i j = K i j ∨ covered p b u i j) :
    triple p b K G u i j = K i j := by
  rcases h with h|h|h|h
  · exact imprint_right (.inl (imprint_right (.inl (imprint_right (.inl h)))))
  · exact imprint_right (.inl (imprint_right (.inl (imprint_right (.inr h)))))
  · exact imprint_right (.inl (imprint_right (.inr h)))
  · exact imprint_right (.inr h)

theorem print_right (h : G i j = K i j ∨ ∃ u, (u = p.2.1.2 ∨ visits l u) ∧ covered p b u i j) :
    printAll p b K G l i j = K i j := by
  rw [printAll,Tape.fold_push]
  apply triple_right
  have go : G i j = K i j ∨ (∃ u, visits l u ∧ covered p b u i j) ∨ covered p b p.2.1.2 i j := by
    rcases h with h|⟨u,rfl|m,t⟩
    · exact .inl h
    · exact .inr (.inr t)
    · exact .inr (.inl ⟨u,m,t⟩)
  rcases or_assoc.mpr go with initial|last
  · left
    clear h go
    obtain ⟨n,a⟩ := l
    induction n with
    | zero =>
      simp [Tape.fold,scan]
      simpa [visits] using initial
    | succ n ih =>
      unfold Tape.fold
      rw [scan]
      apply triple_right
      rcases initial with eq|⟨u,⟨r,lt,eq⟩,t⟩
      · exact .inl (ih (.inl eq))
      · change r < n+1 at lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with le|rfl
        · exact .inl (ih (.inr ⟨u,⟨r,le,eq⟩,t⟩))
        · exact .inr (eq.symm ▸ t)
  · exact .inr last

end NR53.Ordinary.HI
