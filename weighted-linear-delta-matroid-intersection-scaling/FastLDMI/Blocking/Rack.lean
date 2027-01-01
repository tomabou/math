import FastLDMI.Blocking.RiseCode

/-! A consecutive range of selected output lists, highest grade first. -/

namespace FastLDMI.Blocking.Layers
open LDMI Finset Forest

abbrev Shelf (U V K : Type) := ℤ × List (Entry U V K)

inductive Rack {U V K : Type} [Field K] [DecidableEq U] [Fintype U]
    [DecidableEq V] [Fintype V] (R : Records U K) (o : U) (rows : U → Word V K)
    (b : ℤ) : ℕ → List (Shelf U V K) → Prop where
  | nil : Rack R o rows b 0 []
  | add {k : ℕ} {L S} (r : Rack R o rows b k L) (u : Output R o rows (b+(k:ℤ)+1) S) :
      Rack R o rows b (k+1) ((b+(k:ℤ)+1,S)::L)

variable {U V K : Type} [Field K] [DecidableEq U] [Fintype U]
    [DecidableEq V] [Fintype V] {R : Records U K} {o : U} {rows : U → Word V K}
    {b : ℤ} {k j : ℕ} {L J : List (Shelf U V K)} {s : Shelf U V K}

theorem Rack.length (r : Rack R o rows b k L) : L.length = k := by
  induction r <;> simp [*]

theorem Rack.concat (r : Rack R o rows b k L) (q : Rack R o rows (b+k) j J) :
    Rack R o rows b (k+j) (J++L) := by
  induction q with
  | nil => exact r
  | @add i J S q u ih =>
    simp only [List.cons_append,← Nat.add_assoc]
    have : b+(k:ℤ)+(i:ℤ) = b+((k+i:ℕ):ℤ) := by omega
    rw [this] at u ⊢
    exact ih.add u

theorem Rack.valid (r : Rack R o rows b k L) (m : s ∈ L) :
    Output R o rows s.1 s.2 ∧ b < s.1 ∧ s.1 ≤ b+k := by
  induction r with
  | nil => contradiction
  | @add i J S q u ih =>
    rcases List.mem_cons.mp m with e|e
    · subst s; exact ⟨u,by simp only; omega,by simp only; omega⟩
    obtain ⟨o,l,h⟩ := ih e
    exact ⟨o,l,by omega⟩

theorem Rack.find (r : Rack R o rows b k L) {t : ℤ} (lo : b < t) (hi : t ≤ b+k) :
    ∃ S, (t,S) ∈ L := by
  induction r with
  | nil => omega
  | @add i J S q u ih =>
    by_cases e : t = b+(i:ℤ)+1
    · subst t; exact ⟨_,List.mem_cons_self⟩
    obtain ⟨S,h⟩ := ih (by omega)
    exact ⟨S,List.mem_cons_of_mem _ h⟩

theorem Rack.unique (r : Rack R o rows b k L) : (L.map Prod.fst).Nodup := by
  induction r with
  | nil => simp
  | @add i J S q u ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro h
    obtain ⟨p,m,e⟩ := List.mem_map.mp h
    have := (q.valid m).2.2
    dsimp only at e
    omega

def supply (L : List (Shelf U V K)) := tally L (fun s => s.2.length)

theorem Rack.bound (r : Rack R o rows b k L) (C : Finset V) (g : V → ℤ)
    (z : ∀ i, Supp (C.filter (fun x => g x = R.g i)) (Word.decode (rows i))) :
    supply L ≤ C.card := by
  have e : supply L ≤ (C.filter (fun x => g x ≤ b+k)).card := by
    induction r with
    | nil => exact zero_le _
    | @add i J S q u ih =>
      let A := C.filter fun x => g x = b+(i:ℤ)+1
      let B := C.filter fun x => g x ≤ b+(i:ℤ)
      have h : S.length ≤ A.card := u.bound _ (fun j eq => by
        have := z j
        rw [eq] at this
        exact this)
      have d : Disjoint A B := by
        simp only [disjoint_left,A,B,mem_filter]; omega
      have a : A ∪ B ⊆ C.filter (fun x => g x ≤ b+((i+1:ℕ):ℤ)) := by
        intro x hx
        simp only [A,B,mem_union,mem_filter] at hx ⊢
        grind
      exact (Nat.add_le_add h ih).trans ((card_union_of_disjoint d).ge.trans (card_le_card a))
  exact e.trans (card_le_card (filter_subset _ _))

end FastLDMI.Blocking.Layers
