import Rank2.UniformForest.Neutral

/-! Decision-tree decoding of the BFS fields. The same label is
emitted for arbitrary observation functions, not just a fixed gauge. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Rank2.UniformForest.Scan
open Forest.Bfs Forest.Bfs.Device
variable {A : Wire} {m d j : ℕ}
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}
    {x : A K} {u k lo : ℕ}

theorem binary {p : Code A Index} (hp : Reads h p x u) (hl : lo ≤ u)
    (hu : u < lo+2^k) : Neutral h (readNat p k lo) x u := by
  induction k generalizing lo with
  | zero =>
    have he : lo = u := by simp at hu;omega
    subst lo
    rw [readNat]
    exact .label ..
  | succ k ih =>
    let mid := lo+2^k
    have ht : Reads h (.le (.number mid) p) x (decide (mid ≤ u)) := by
      simp only [Reads,Code.run,Run.bind,Run.step,hp.1,hp.2,Nat.max_zero,and_self]
    rw [readNat]
    rw [pow_succ] at hu
    refine Neutral.branch ht ?_
    by_cases hc : mid ≤ u
    · rw [ite_eq_left (decide_eq_true hc)]
      exact ih hc (by omega)
    rw [ite_eq_right (mt of_decide_eq_true hc)]
    exact ih hl (lt_of_not_ge hc)

theorem recover {p : Code A Index} (hp : Reads h p x u) (hu : u < m) :
    Neutral h (recoverNat m p) x u := by
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  exact binary hp (Nat.zero_le _) (by rw [zero_add]; exact hu.trans ht)

theorem recoverIdx {p : Code A (Site m)} {v : Fin m} (hp : Reads h p x v) :
    Neutral h (recoverSite p) x v := by
  have ht : Reads h p.toNat x v.val := by
    simp only [Reads,Code.run,Run.bind,Run.step,hp.1,hp.2,Nat.max_zero,and_self]
  refine (recover ht v.isLt).bind ?_
  rw [dite_eq_left v.isLt]
  exact .label ..

theorem ticketRead {p : Code A (TicketW m)} {a : Ticket m} (hp : Reads h p x (card a))
    (ha : a.depth < m) : Neutral h (readCard p) x (card a) :=
  (Neutral.readFlag hp.fst).zip ((recoverIdx hp.snd.fst).zip
    ((recoverIdx hp.snd.snd.fst).zip (recover hp.snd.snd.snd ha)))

theorem plugRead {p : Code A (Plug m)} {a : Pointer m} (hp : Reads h p x a) :
    Neutral h (readPlug p) x a :=
  (Neutral.readFlag hp.fst).zip (recoverIdx hp.snd)

theorem adviceRead {p : Code A (RecordW m)} {a : Advice m} (hp : Reads h p x (put a)) :
    Neutral h (readRecord p) x (put a) :=
  (Neutral.readFlag hp.fst).zip ((plugRead hp.snd.fst).zip (plugRead hp.snd.snd))

theorem observeRead (f : Forest.Bfs.Labels m) (l : Ledger m) (hd : ∀ i, (f i).depth < m) :
    Neutral h (Device.observe m) (x,readings f l) (Device.view f l) := by
  apply Neutral.collect
  intro i
  exact (ticketRead ⟨rfl,rfl⟩ (hd i)).zip (adviceRead (a:=l i) ⟨rfl,rfl⟩)

end Rank2.UniformForest.Scan
