import FastLDMI.ScalingObservation

/-!
# A finite observation interval

The counters are determined by the events of the interval. A common price
movement is credited its actual increase in dual potential. A tight exchange
pays the sum of dual prices of the deleted terminals. A coordinate update
receives exactly the two counters defined by the mark rule. These are charges
for the amortized proof, not execution times.
-/

namespace FastLDMI.Scaling

open Finset

structure Bill where
  width : Nat
  rent : Nat
  gain : Nat
  up : Nat
  down : Nat

def Bill.zero : Bill := ⟨0,0,0,0,0⟩

def Bill.move (a : Bill) (t δ g : Nat) :=
  {a with width := δ + a.width, rent := t * δ + a.rent, gain := g + a.gain}

def Bill.note (a : Bill) (u d : Nat) :=
  {a with up := u + a.up, down := d + a.down}

def Bill.spent (a : Bill) := a.rent + a.up + a.down

def Bill.add (p q : Bill) : Bill :=
  ⟨p.width+q.width,p.rent+q.rent,p.gain+q.gain,p.up+q.up,p.down+q.down⟩

theorem Bill.add_spent (p q : Bill) : (p.add q).spent = p.spent + q.spent := by
  simp only [Bill.add,Bill.spent]
  omega

namespace Snapshot

variable {T I : Type} [DecidableEq T] [DecidableEq I]
  {b : I → Int} {x y z : Snapshot T I} {a : Bill}

/-- Events between two restarts. No requirement here depends on the final
solution of the digit. In particular the log may stop at any point. -/
inductive Interval (b : I → Int) : Snapshot T I → Snapshot T I → Bill → Prop where
  | empty (x) : Interval b x x .zero
  | move {x y z : Snapshot T I} {a δ g}
      (live : y.live = x.live) (marks : y.marks = x.marks)
      (same : y.paid b = x.paid b)
      (rise : ∀ i ∈ y.live, y.dual i ≤ x.dual i + (δ : Nat))
      (balance : y.potential b = x.potential b + (g : Nat))
      (rate : x.live.card * δ ≤ 16 * g)
      (rest : Interval b y z a) : Interval b x z (a.move x.live.card δ g)
  | exchange {x y z : Snapshot T I} {a}
      (live : y.live ⊆ x.live) (marks : y.marks = x.marks)
      (same : ∀ i ∈ y.live, y.dual i = x.dual i)
      (tight : y.paid b = x.paid b + total x.dual (x.live \ y.live))
      (length : y.length = x.length)
      (rest : Interval b y z a) : Interval b x z a
  | note (x : Snapshot T I) (i : I) {z a}
      (rest : Interval b (x.note i) z a) :
      Interval b x z (a.note (x.rises i) (x.falls i))

namespace Interval

theorem trans {c : Bill} (p : Interval b x y a) (q : Interval b y z c) :
    Interval b x z (a.add c) := by
  induction p with
  | empty =>
    have eq : Bill.zero.add c = c := by cases c; simp [Bill.add,Bill.zero]
    rw [eq]
    exact q
  | @move x y w a δ g live marks same rise balance rate _ ih =>
    simpa only [Bill.add,Bill.move,Nat.add_assoc] using
      (Interval.move live marks same rise balance rate (ih q))
  | exchange live marks same tight length _ ih =>
    exact .exchange live marks same tight length (ih q)
  | note x i _ ih =>
    simpa only [Bill.add,Bill.note,Nat.add_assoc] using Interval.note x i (ih q)

theorem counts (p : Interval b x y a) :
    y.live ⊆ x.live ∧ y.live.card * a.width ≤ a.rent ∧ a.rent ≤ 16 * a.gain := by
  induction p with
  | empty => simp [Bill.zero]
  | @move x y z a δ g live _ _ _ _ rate _ ih =>
    obtain ⟨h,lo,hi⟩ := ih
    rw [live] at h
    have e := Nat.mul_le_mul_right δ (card_le_card h)
    simp only [Bill.move, Nat.mul_add]
    exact ⟨h,Nat.add_le_add e lo,Nat.add_le_add rate hi⟩
  | exchange live _ _ _ _ _ ih => exact ⟨ih.1.trans live,ih.2⟩
  | note _ _ _ ih => exact ih

theorem potential_eq (p : Interval b x y a) :
    y.potential b = x.potential b + a.gain - 4 * (a.up : Int) := by
  induction p with
  | empty => simp [Bill.zero]
  | move _ _ _ _ e _ _ ih =>
    simp only [Bill.move]
    omega
  | @exchange x y z a live _ same tight len _ ih =>
    have e : total y.dual y.live = total x.dual y.live := sum_congr rfl same
    have f : total x.dual (x.live \ y.live) + total x.dual y.live =
        total x.dual x.live := sum_sdiff live
    have q : y.potential b = x.potential b := by
      unfold potential
      omega
    rw [q] at ih
    exact ih
  | note x i _ ih =>
    rw [note_potential] at ih
    simp only [Bill.note]
    omega

theorem sum_eq [Fintype I] (p : Interval b x y a) :
    total y.z univ = total x.z univ + a.up - (a.down : Int) := by
  induction p with
  | empty => simp [Bill.zero]
  | move _ eq _ _ _ _ _ ih | exchange _ eq _ _ _ _ ih =>
    unfold Snapshot.z at ih ⊢
    rw [eq] at ih
    exact ih
  | note x i _ ih =>
    rw [note_sum] at ih
    simp only [Bill.note]
    omega

theorem within (p : Interval b x y a) {seed : I → Int}
    (h : ∀ i, Mark.Within (seed i) (x.marks i)) :
    ∀ i, Mark.Within (seed i) (y.marks i) := by
  induction p with
  | empty => exact h
  | move _ eq _ _ _ _ _ ih | exchange _ eq _ _ _ _ ih =>
    exact ih (by rw [eq]; exact h)
  | note x i _ ih =>
    apply ih
    intro j
    by_cases e : j = i
    · subst j
      simp only [Snapshot.note, Function.update_self]
      exact (h i).update _
    · simp only [Snapshot.note, Function.update_of_ne e]
      exact h j

theorem displacement (p : Interval b x y a) (start : ∀ i, (x.marks i).seen = none) :
    ∀ i, x.z i - 1 ≤ y.z i ∧ y.z i ≤ x.z i + 1 := by
  have e : ∀ i, Mark.Within (x.z i) (x.marks i) := by
    intro i
    simp only [Mark.Within, start]
    rfl
  exact fun i => (p.within e i).bounds

/-- Total cost of the endpoint includes the accumulated payment for
deleted terminals. Each such price can have risen by at most the sum of
the common widths. -/
theorem endpoint (p : Interval b x y a) :
    y.paid b + 4 * (a.up : Int) ≤ x.paid b + total x.dual (x.live \ y.live) +
      (((x.live \ y.live).card * a.width : Nat) : Int) := by
  induction p with
  | empty => simp [Bill.zero,total]
  | @move x y z a δ g live _ same rise _ _ _ ih =>
    have e := total_shift (s:=y.live \ z.live) (f:=x.dual) (g:=y.dual) (δ:=(δ : Int))
      (fun i hi => rise i (mem_sdiff.mp hi).1)
    rw [← Int.natCast_mul,live] at e
    rw [live] at ih
    simp only [Bill.move, Nat.mul_add]
    omega
  | @exchange x y z a live _ same tight _ tail ih =>
    have h := tail.counts.1
    have e : total y.dual (y.live \ z.live) = total x.dual (y.live \ z.live) :=
      sum_congr rfl (fun i hi => same i (mem_sdiff.mp hi).1)
    have split : total x.dual (x.live \ y.live) + total x.dual (y.live \ z.live) =
        total x.dual (x.live \ z.live) := by
      unfold total
      rw [sum_sdiff_eq_sub live,sum_sdiff_eq_sub h,sum_sdiff_eq_sub (h.trans live)]
      omega
    have card : (y.live \ z.live).card ≤ (x.live \ z.live).card :=
      card_le_card (sdiff_subset_sdiff live (Subset.refl _))
    have c := Nat.mul_le_mul_right a.width card
    omega
  | note x i _ ih =>
    rw [note_paid] at ih
    simp only [Snapshot.note, Bill.note] at ih ⊢
    omega

end Interval
end Snapshot
end FastLDMI.Scaling
