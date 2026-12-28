import GMP.Time.Search.RunKey

/-!
# Calendar and filter budget of a single visit

There is just one terminal allowance, whether the calendar was
empty or the visit ended on a hit. A mutation pays all the fixed
overheads, including the two loop tests.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change

variable {K Z X : Type} [LinearOrder K] {P : Dock K Z X} {D : Channel K}
  {n m k budget : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {A : Layout K n m} {I : Station Z → Prop} {R : Station Z → ℕ}
  {q : Station Z} {key : K}

structure Fetched (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (A : Layout K n m) (I : Station Z → Prop) (R : Station Z → ℕ) (budget : ℕ)
    (q : Station Z) (M : Device K (Station Z) X (Node n m)) : Prop where
  view : (M.fetch q).1.1.view G s = q.view G s
  keep : I (M.fetch q).1.1
  quiet : (M.fetch q).1.2.1 = false →
    (M.fetch q).2 + (M.fetch q).1.1.price G s R ≤ q.price G s R + 256 + budget
  take : (M.fetch q).1.2.1 = true → A.First (q.view G s) (M.fetch q).1.2.2 →
    (M.fetch q).2 + (M.fetch q).1.1.price G s R ≤ q.price G s R + 256 ∧
      rated G s I R (M.fetch q).1.1 (A.act (M.fetch q).1.2.2 (q.view G s))
        (M.update ((M.fetch q).1.1,(M.fetch q).1.2.2))

private theorem combine {x y u v i j price add : ℕ} (eq : x = y)
    (a : u + v + i ≤ j + add) (b : price ≤ u + v + 256) :
    price + (x+i) ≤ y+j+256+add := by omega

theorem Policy.fetched (h : Policy P G s k A I R budget) (d : Matches D G s k A)
    (a : I q) (inv : A.inv (q.view G s)) :
    Fetched G s A I R budget q ((P.device D).lift (Names.decode n m)) := by
  obtain ⟨same,entry,fee⟩ := h.fetch d a inv
  obtain ⟨_,_,stamp,ok,charge⟩ := h.front a inv
  have eq : (P.closed q).1.core = q.core := congrArg Prod.snd stamp
  let z := (P.device D).fetch q
  have val : z.1.1 = (P.closed q).1 := same
  have total : z.2 + (P.closed q).1.price G s R ≤ q.price G s R + 256 + P.extra q budget :=
    combine (congrArg (Core.credit G s) eq) charge fee
  constructor
  · change z.1.1.view G s = _
    rw [val]
    exact congrArg (Core.view G s) eq
  · change I z.1.1
    rw [val]
    exact ok
  · intro _
    change z.2 + z.1.1.price G s R ≤ _
    rw [val]
    exact total.trans (Nat.add_le_add_left (by unfold Dock.extra; split <;> omega) _)
  intro hit first
  change z.1.2.1 = true at hit
  change (if z.1.2.1 then some z.1.2.2 else none) = _ at entry
  rw [hit,ite_eq_left rfl] at entry
  have idx := (Array.getElem?_eq_some_iff.mp entry.symm).choose
  have zero : P.extra q budget = 0 := ite_eq_right idx.ne
  rw [zero,Nat.add_zero] at total
  change z.2 + z.1.1.price G s R ≤ _ ∧
    rated G s I R z.1.1 (A.act z.1.2.2 (q.view G s))
      (((P.device D).lift (Names.decode n m)).update (z.1.1,z.1.2.2))
  rw [val]
  exact ⟨total,h.run_key d a inv entry.symm first⟩

end GMP.Search.Schedule
