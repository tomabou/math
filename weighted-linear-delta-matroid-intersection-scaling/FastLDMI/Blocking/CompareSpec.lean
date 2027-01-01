import FastLDMI.Blocking.Compare

/-!
A failed comparison has constant amortised cost in units of a linear
scan. A successful one pays one scan per layer. Two scan credits per
colour pay for all retries.
-/

namespace FastLDMI.Blocking.Root.Compare
variable {K : Type} [Field K] {m n k price : ℕ}

structure Post {n : ℕ} {s : Shape n} (d : Deck K k s) (price : ℕ)
    (c : s.Labels) (u : Duo n) (x : Answer s) : Prop where
  sound : d.Sound x.value.1
  fail : x.value.2 = none → ¬ d.reach.apart u.1 u.2
  path : ∀ a, x.value.2 = some a → d.Chosen x.value.1 u a
  cost : x.cost + price * (2 * s.lights x.value.1) ≤
    price * (2 * s.lights c + s.demand x.value.2)

def Correct {n : ℕ} {s : Shape n} (d : Deck K k s) (price : ℕ) (query : Query s) :=
  ∀ c u, d.Sound c → Post d price c u (query c u)

variable [DecidableEq K]

theorem start_ok (l : Flags n) (h : 42 ≤ price) :
    Correct (Deck.base (K := K) (k := k) l) price (fun _ u => start K l u) := by
  intro c u _
  simp only [start,Term.run_eq,endpoints_work]
  split
  · next good =>
      exact ⟨trivial,by simp,fun _ _ => (endpoints_val _ _).mp good,
        by simpa [Shape.lights,Shape.demand,Shape.height]⟩
  · next bad =>
      exact ⟨trivial,fun _ link => bad ((endpoints_val _ _).mpr link),by simp,
        by simpa [Shape.lights,Shape.demand]⟩

theorem local_le (l : Flags m) (b : Buffer K m n k) (u : Duo n) (c : Colours m)
    (h : 1000*(k+1)*(m+1) ≤ price) :
    (Probe.rows b l c u.1 u.2).cost + (Probe.joinCode (K := K) (m := m)).work + 30 ≤ price := by
  rw [Probe.join_work]
  have := Probe.rows_le b l c u.1 u.2
  nlinarith

theorem row_pick {l : Flags m} {b : Buffer K m n k} {u : Duo n} {v : Duo m} {c : Colours m}
    (h : (Probe.rows b l c u.1 u.2).value = some v) :
    Pick l c (pairAt (Buffer.value b) u.1 u.2) (List.finRange m) v.1 v.2 := by
  rw [Probe.rows_val] at h
  exact choose_pick (List.nodup_finRange _) h

end FastLDMI.Blocking.Root.Compare
