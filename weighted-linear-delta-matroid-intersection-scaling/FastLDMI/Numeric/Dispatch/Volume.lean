import FastLDMI.Numeric.Dispatch.Tail

/-!
# Total stage weights and counts

The calculation includes every restart, every individual operation and
the first normalization. The only lower-range parameter is the product
condition on the small-range coefficient and threshold.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch

open Scaling

def localFactor (n f : ℕ) := 5000000*f + 200*Upper.levels n

def volume (n f : ℕ) := 5 + localFactor n f * (quota n + 1024*(quota n+1))

theorem volume_le (n : ℕ) {f : ℕ} (hf : 0 < f) :
    volume n f ≤ 1500000000000*f*(bits n)^2 := by
  have b : 1 ≤ bits n := Nat.succ_pos _
  have l : f ≤ f*bits n := by simpa using Nat.mul_le_mul_left f b
  have r : bits n ≤ f*bits n := by simpa using Nat.mul_le_mul_right (bits n) hf
  have scale : localFactor n f ≤ 5100000*(f*bits n) := by
    unfold localFactor Upper.levels
    omega
  have q : quota n + 1024*(quota n+1) ≤ 264000*bits n := by
    unfold quota
    omega
  have room := Nat.mul_le_mul scale q
  have full : 1 ≤ f*bits n^2 := Nat.mul_pos hf (Nat.pow_pos b)
  rw [show 5100000*(f*bits n)*(264000*bits n) =
      1346400000000*(f*bits n^2) by ring] at room
  rw [volume,Nat.mul_assoc 1500000000000]
  omega

namespace Engine

variable {I K X : Type} {t m : ℕ} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {x y : Node t m X} {A : Mat (Axes (Fin t) I) K}
    {b : I → ℤ} {w : Window} {r : Route m} {a : Clock}
    {es : List Event} {p : Panel} {ps : List Panel} {u f : ℕ}

theorem System.medium (s : E.System A b) : E.data.M ≤ 4*E.n := by
  have h := Nat.mul_le_mul_left E.data.M E.data.large
  have sq := s.square
  rw [Nat.pow_two] at sq
  omega

theorem Book.local_bound (s : E.System A b) (h : E.Book A b w x y r a es)
    (rate : Rate E.data.M E.Q u f) (cap : (bill es).spent ≤ budget E.n (Scaling.quota E.n)) :
    E.n + E.data.M + stages E.data.M u w.zone es ≤
      localFactor E.n f * (E.n + (bill es).spent) := by
  have lim := s.medium
  have l : E.n ≤ f*E.n := by simpa using Nat.mul_le_mul_right E.n rate.pos
  have k : (bill es).spent ≤ f*(bill es).spent := by
    simpa using Nat.mul_le_mul_right (bill es).spent rate.pos
  unfold localFactor
  rw [Nat.add_mul,Nat.mul_assoc 5000000,Nat.mul_assoc 200,Nat.mul_add f,Nat.mul_add (Upper.levels E.n)]
  cases hi : w.zone.high with
  | true =>
    have top := h.upper s hi u cap
    rw [Nat.add_mul (5:ℕ),Nat.mul_assoc 4] at top
    omega
  | false =>
    have tail := h.lower s hi rate
    rw [Nat.mul_assoc 4200003,Nat.mul_add] at tail
    omega

theorem Segment.bound (s : E.System A b) (h : E.Segment A b x y a p)
    (rate : Rate E.data.M E.Q u f) (cap : p.charge.spent ≤ budget E.n (Scaling.quota E.n)) :
    weight E.n E.data.M u p ≤ localFactor E.n f * (E.n + p.charge.spent) := by
  cases h with
  | run _ _ _ _ _ _ _ _ _ book =>
    simp only [weight,Bill.add_spent] at cap ⊢
    exact (book.local_bound s rate (by omega)).trans
      (Nat.mul_le_mul_left _ (by omega))

def spend (ps : List Panel) := ((ps.map Panel.charge).map Bill.spent).sum

@[simp] theorem spend_cons (p : Panel) (ps : List Panel) :
    spend (p::ps) = p.charge.spent + spend ps := rfl

theorem Journey.bound (s : E.System A b) (h : E.Journey A b x y a ps)
    (rate : Rate E.data.M E.Q u f) (cap : spend ps ≤ budget E.n (Scaling.quota E.n)) :
    (ps.map (weight E.n E.data.M u)).sum ≤
      localFactor E.n f * (ps.length*E.n + spend ps) := by
  induction h with
  | done => simp
  | more step _ ih =>
    rw [spend_cons] at cap
    have k := step.bound s rate (by omega)
    have l := ih (by omega)
    rw [List.map_cons,List.sum_cons,List.length_cons,spend_cons,Nat.add_mul,Nat.one_mul]
    refine (Nat.add_le_add k l).trans ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

def Comparator (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K)
    (b : I → ℤ) (x : Node t m X) :=
  ∃ d, Complete A d ∧ (E.snap x).cost b d ≤
    (E.snap x).potential b + (allowance E.n (Scaling.quota E.n) : ℤ)

theorem Record.bound (s : E.System A b) (h : E.Record A b x y a ps)
    (rate : Rate E.data.M E.Q u f) (cmp : E.Comparator A b x) :
    whole E.n E.data.M u ps ≤ volume E.n f * E.n := by
  have qu := h.quota s
  have cap : spend ps ≤ budget E.n (Scaling.quota E.n) := h.spent s cmp
  have med := s.medium
  cases h with
  | go _ _ j =>
    rw [whole,volume,Nat.add_mul,Nat.mul_assoc (localFactor ..),Nat.add_mul (Scaling.quota E.n)]
    apply Nat.add_le_add (by omega)
    refine (j.bound s rate cap).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.add_le_add (Nat.mul_le_mul_right _ qu) cap

theorem Record.cycles_bound (s : E.System A b) (h : E.Record A b x y a ps)
    (rate : Rate E.data.M E.Q u f) (cmp : E.Comparator A b x) :
    cycles ps + 1 ≤ volume E.n f * E.data.M := by
  have le := (weight_least E.n E.data.M u ps).trans (h.bound s rate cmp)
  apply Nat.le_of_mul_le_mul_right _ E.data.large
  rw [Nat.mul_assoc,← Nat.pow_two]
  exact le.trans (Nat.mul_le_mul_left _ s.cover)

theorem Record.basic_bound (s : E.System A b) (h : E.Record A b x y a ps)
    (rate : Rate E.data.M E.Q u f) (cmp : E.Comparator A b x) :
    a.basic ≤ 190000 * volume E.n f * E.n^2 * E.data.M := by
  exact (h.basic s).trans ((Nat.mul_le_mul_right _ (h.cycles_bound s rate cmp)).trans
    (le_of_eq (by ring)))

end Engine
end FastLDMI.Numeric.Dispatch
