import FastLDMI.Numeric.Dispatch.Top

/-!
# Counting tail stages, including truncated moves

The proof-only rank uses a stopped flag. A move short of its ceiling
either contracts an edge or makes the next test succeed, so this rank
decreases. A full move pays for its stage by terminal rent. Summing
these two alternatives directly avoids rounding or asymptotic estimates.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine

variable {I K X : Type} {t m : ℕ} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {x y : Node t m X} {A : Mat (Axes (Fin t) I) K}
    {b : I → ℤ} {w : Window} {r : Route m} {a : Clock}
    {es : List Event} {e : Event}

/-- Mathematical rank. No branch in the numerical code tests this flag. -/
noncomputable def rank (E : Engine t m I K X) (x : Node t m X) : ℕ := by
  classical
  exact 2*((E.live x).card + x.tree.verts.card) +
    if (E.face x).chart.stopped then 1 else 0

theorem Current.floor (p : E.Current A b w x) :
    w.zone.1 = Zone.floor w.initial := by rw [p.zone]; rfl

theorem Current.floor_pos (p : E.Current A b w x) :
    0 < w.zone.1 := by rw [p.floor]; exact Zone.floor_pos _

theorem Current.tail_size (p : E.Current A b w x) (low : w.zone.high = false) :
    w.zone.1 ≤ 128*E.data.M := by
  have hi : w.initial ≤ 128*E.data.M := by
    rw [p.zone] at low
    simpa [Zone.high,Zone.make] using low
  exact p.inside.2.1.trans (p.initial.trans hi)

theorem Current.cap_eq (p : E.Current A b w x) (low : w.zone.high = false) :
    w.zone.cap =
      if E.Q ≤ w.zone.1 then some (Zone.span E.n w.zone.1) else none := by
  have hi : ¬128*E.data.M < w.initial := by
    rw [p.zone] at low
    simpa [Zone.high,Zone.make] using low
  rw [p.zone]
  simp [Zone.cap,Zone.make,hi]

theorem Current.rank (p : E.Current A b w x) : E.rank x + 1 ≤ 14*w.zone.1 := by
  have small := (p.normal.ready p.pos).linear
  have t1 := p.initial
  have t2 := Zone.below w.initial
  rw [p.floor]
  unfold Engine.rank
  split <;> omega

theorem Fact.tail_rank (p : E.Fact b w x y .again e) (low : w.zone.high = false) :
    E.rank y ≤ E.rank x ∧ (E.rank y < E.rank x ∨ w.zone.cap = some e.width) := by
  have ht := card_le_card p.live
  have hv := card_le_card p.kept
  unfold rank
  rcases p.tail low rfl with lt|⟨st,cap|edge|ok⟩
  · split_ifs <;> omega
  · rw [if_pos st]
    exact ⟨by split <;> omega,Or.inr cap⟩
  · split_ifs <;> omega
  · rw [if_pos st,if_neg ok]
    omega

theorem Fact.stage_rate (cur : E.Current A b w x) (n : E.Normal y A b)
    (p : E.Fact b w x y .again e) (low : w.zone.high = false) :
    E.n + E.n * E.rank y ≤ E.n * E.rank x + w.zone.1 * e.bill.rent := by
  obtain ⟨le,lt|cap⟩ := p.tail_rank low
  · have h := Nat.mul_le_mul_left E.n (show E.rank y + 1 ≤ E.rank x from lt)
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  · rw [cur.cap_eq low] at cap
    split at cap
    next =>
      have eq := Option.some.inj cap
      have bound := Zone.span_cover (n:=E.n) cur.floor_pos
      rw [eq] at bound
      have size := (cur.next n p).inside.2.1
      have rent : E.n ≤ w.zone.1 * e.bill.rent := by
        rw [p.paid]
        refine bound.trans ?_
        rw [show e.width * (w.zone.1 * w.zone.1) =
          w.zone.1 * (w.zone.1 * e.width) by ring]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ size)
      have := Nat.mul_le_mul_left E.n le
      omega
    next => cases cap

theorem Book.count_aux (h : E.Book A b w x y r a es) (low : w.zone.high = false) :
    E.n*es.length ≤ E.n*(E.rank x+1) + w.zone.1*(bill es).rent := by
  induction h with
  | stop =>
    simp only [List.length_cons,List.length_nil,Nat.mul_add,Nat.mul_one,Nat.mul_zero]
    omega
  | @next x v y r a c e es cur _ fact tail ih =>
    have k := fact.stage_rate cur tail.start.normal low
    simp only [List.length_cons,bill,Bill.add,Nat.mul_add,Nat.mul_one] at ih ⊢
    omega

theorem Book.count (h : E.Book A b w x y r a es) (low : w.zone.high = false) :
    E.n*es.length ≤ w.zone.1*(14*E.n + (bill es).rent) := by
  have k := Nat.mul_le_mul_left E.n h.start.rank
  rw [show E.n*(14*w.zone.1) = w.zone.1*(14*E.n) by ring] at k
  rw [Nat.mul_add]
  exact (h.count_aux low).trans (Nat.add_le_add_right k _)

end FastLDMI.Numeric.Dispatch.Engine
