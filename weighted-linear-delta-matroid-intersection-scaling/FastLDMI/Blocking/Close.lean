import FastLDMI.Blocking.Machine

namespace FastLDMI.Blocking.Root.Machine
open MM
variable {K : Type} [Field K] [DecidableEq K] {n M : ℕ} {s : Shape n} {g : Seed}
  {u : Machine K s} {c : s.Labels}

structure Closed (u v : Machine K s) (c : s.Labels)
    (d : Deck K (2*u.pending+2) s) (q : Buffer K n n (2*u.pending+2)) : Prop where
  safe : v.Safe
  count : v.twice = u.twice + 2
  mono : u.groups ≤ v.groups
  surface : v.board = (d.web,Buffer.value q)
  reserve : v.deck.reserve = d.reserve
  labels : v.labels = c
  top : v.top = u.top

theorem close_ok (h : Thin g) (sg : u.pending ≤ u.groups) (d : Deck K (2*u.pending+2) s)
    (q : Buffer K n n (2*u.pending+2)) (v : d.Valid) (z : Skew (Buffer.value q))
    (low : d.Sound c) (high : d.reach.Sound u.top)
    (m : 2*s.mass K d.web + (u.twice+2)*s.height ≤ 2*s.size) :
    Closed u (close g u c d q).value c d q := by
  unfold close
  split
  · next eq =>
    have t : (u.groups+1)*(u.groups+1+1)+2*0 = u.twice+2 := by
      rw [twice,eq]
      ring
    have w := Deck.flush_web h d
    have y := Buffer.flush_val h q
    refine ⟨⟨Nat.zero_le _,Deck.flush_valid h v,?_,Deck.flush_sound h low,?_,?_⟩,t,
      Nat.le_succ _,?_,Deck.flush_reserve _ _,rfl,rfl⟩
    · simpa only [y] using z
    · simpa only [Deck.flush_reach h] using high
    · simp only [twice,t,w]
      exact m
    · simp only [board,w,y]
  · next ne =>
    have t : u.groups*(u.groups+1)+2*(u.pending+1) = u.twice+2 := by unfold twice; ring
    exact ⟨⟨Nat.lt_of_le_of_ne sg ne,v,z,low,high,by simp only [twice,t]; exact m⟩,
      t,le_rfl,rfl,rfl,rfl,rfl⟩

theorem close_le (fee : Enough g K s M) (u : Machine K s) (c : s.Labels)
    (d : Deck K (2*u.pending+2) s) (q : Buffer K n n (2*u.pending+2))
    (bound : (u.twice+2)*s.height ≤ 2*s.size) :
    (close g u c d q).cost + M*u.groups ≤ M*(close g u c d q).value.groups + 11 := by
  unfold close
  split
  · next eq =>
    have size : (2*u.pending+2)^2 * s.height ≤ 8*s.size := by
      have b : (2*u.pending+2)^2 ≤ 4*(u.twice+2) := by rw [twice,eq]; nlinarith
      exact (Nat.mul_le_mul_right _ b).trans (by nlinarith)
    have charge := fee _ size
    have x := Deck.flush_le g d
    have y := Buffer.flush_le g q
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  · simp only; omega

end FastLDMI.Blocking.Root.Machine
