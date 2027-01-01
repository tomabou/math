import FastLDMI.Blocking.Close

namespace FastLDMI.Blocking.Root.Machine
open MM

variable {K : Type} [Field K] [DecidableEq K] {n M P : ℕ} {s : Shape n} {g : Seed}
  {u : Machine K s} {c : s.Labels} {i : Duo n} {a : s.Path}

structure Committed (u v : Machine K s) (c : s.Labels) (i : Duo n) (a : s.Path) : Prop where
  safe : v.Safe
  count : v.twice = u.twice + 2
  mono : u.groups ≤ v.groups
  enabled : s.Can K u.board (i,a)
  played : v.board = s.play K u.board (i,a)
  reserve : v.deck.reserve = (u.deck.advance i a).value.reserve
  labels : v.labels = c
  top : v.top = u.top

theorem commit_ok (h : Thin g) (v : u.Safe) (col : u.deck.Sound c)
    (pick : u.deck.Chosen c i a) (edge : Buffer.value u.central i.1 i.2 ≠ 0) :
    Committed u (commit g u c i a).value c i a := by
  have m := Shape.consumes pick.route
  have mass : 2*s.mass K (u.deck.advance i a).value.web + (u.twice+2)*s.height ≤ 2*s.size := by
    rw [Deck.web_advance]
    have := v.bound
    nlinarith
  have next : Skew (Buffer.value (Buffer.insert.val (u.central,i,i))) := by
    rw [Buffer.insert_val]
    exact v.skew.next edge
  have out := close_ok h v.group (u.deck.advance i a).value (Buffer.insert.val (u.central,i,i))
    (pick.valid_advance v.deck col) next (pick.sound_advance col) (pick.survive.colours v.upper) mass
  simp only [commit,Term.run_eq]
  refine ⟨out.safe,out.count,out.mono,⟨pick.route,edge⟩,?_,out.reserve,out.labels,out.top⟩
  rw [out.surface,Deck.web_advance,Buffer.insert_val]
  rfl

theorem Committed.consumes {v : Machine K s} (r : Committed u v c i a) :
    s.mass K v.deck.web + s.height ≤ s.mass K u.deck.web := by
  change s.mass K v.board.1 + s.height ≤ _
  rw [r.played]
  exact Shape.consumes r.enabled.1

theorem commit_le (fee : Enough g K s M) (v : u.Safe)
    (r : Committed u (commit g u c i a).value c i a) (hp : 1000*(2*u.groups+3) ≤ P) :
    (commit g u c i a).cost + P * (commit g u c i a).value.deck.reserve + M*u.groups ≤
      P*u.deck.reserve + 8*(P*s.size) + M*(commit g u c i a).value.groups := by
  have h := v.group
  have hP : 1000*(2*u.pending+3) ≤ P := by omega
  have adv := Deck.advance_le u.deck i a hP
  have extra := Buffer.insert_le (K := K) (m := n) (n := n) (k := 2*u.pending)
  have ins := extra.trans (show 1000*(n+n+1)*(2*u.pending+1) ≤ P*(n+n+1) by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega))
  have mass := Nat.le_trans (Nat.le_add_left _ _) r.safe.bound
  rw [r.count] at mass
  have cl := close_le fee u c (u.deck.advance i a).value (Buffer.insert.val (u.central,i,i)) mass
  have width := Nat.mul_le_mul_left P s.width
  rw [r.reserve]
  simp only [commit,Term.run_eq,Nat.mul_add,Nat.mul_one] at adv ins width ⊢
  omega

end FastLDMI.Blocking.Root.Machine
