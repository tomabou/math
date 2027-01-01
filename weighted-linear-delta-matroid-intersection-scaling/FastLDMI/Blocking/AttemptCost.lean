import FastLDMI.Blocking.Attempt

/-!
Each cell inspection gets one read budget `P`. Comparisons, colour
merges and outer products are paid by decreasing the state potential.
A completed group additionally receives one flush budget `M`.
-/

namespace FastLDMI.Blocking.Root.Machine
open MM

variable {K : Type} [Field K] [DecidableEq K] {n P M : ℕ} {s : Shape n} {g : Seed}
  {u : Machine K s} {i : Duo n} {a : s.Path}

abbrev trial (u : Machine K s) (i : Duo n) := Compare.search u.deck u.labels i

def control (u : Machine K s) :=
  (test (K := K) (n := n) (k := 2*u.pending)).work

theorem test_le (h : u.Safe) (p : 1000*(2*u.groups+3) ≤ P) : u.control + 30 ≤ P := by
  rw [control,test_work]
  have := h.group
  omega

theorem trial_spec (h : u.Safe) (p : 1000*(2*u.groups+3) ≤ P) (i : Duo n) :
    Compare.Post u.deck (P*s.size) u.labels i (u.trial i) :=
  Compare.search_ok h.deck (Nat.mul_le_mul_right _ (by have := h.group; omega))
    _ i h.lower

theorem merged_le (v : u.Safe) (p : 1000*(2*u.groups+3) ≤ P)
    (diff : u.top i.1 ≠ u.top i.2) (failed : (u.trial i).value.2 = none) :
    u.control + (u.trial i).cost + (Probe.joinCode (K := K) (m := n)).work + 30 +
        (u.recolour (u.trial i).value.1 (merge u.top i.1 i.2)).potential P ≤
      u.potential P + P := by
  have ctl := test_le v p
  have cost := (trial_spec v p i).cost
  rw [failed,Shape.demand] at cost
  have down := colours_merge (List.mem_finRange i.1) (List.mem_finRange i.2) diff
  have save := Nat.mul_le_mul_left (P*s.size) (Nat.succ_le_of_lt down)
  have fee : 4+n*54 ≤ P*s.size := by
    have := s.width
    nlinarith
  rw [Probe.join_work]
  simp only [potential,recolour,Nat.succ_eq_add_one,two_mul,Nat.mul_add,Nat.mul_one] at cost save ⊢
  omega

theorem committed_le (fee : Enough g K s M) (v : u.Safe) (p : 1000*(2*u.groups+3) ≤ P)
    (found : (u.trial i).value.2 = some a)
    (r : Committed u (commit g u (u.trial i).value.1 i a).value (u.trial i).value.1 i a) :
    u.control + (u.trial i).cost + (commit g u (u.trial i).value.1 i a).cost + 30 +
        (commit g u (u.trial i).value.1 i a).value.potential P + M*u.groups ≤
      u.potential P + M*(commit g u (u.trial i).value.1 i a).value.groups + P := by
  have ctl := test_le v p
  have cost := (trial_spec v p i).cost
  rw [found,Shape.demand] at cost
  have adv := commit_le fee v r p
  have drop := Nat.mul_le_mul_left (P*s.size) r.consumes
  have ht : 1 ≤ s.height := by cases s <;> simp [Shape.height]
  have paid := Nat.mul_le_mul_left (P*s.size) ht
  simp only [potential,r.labels,r.top,two_mul,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 16]
    at cost drop paid ⊢
  omega

end FastLDMI.Blocking.Root.Machine
