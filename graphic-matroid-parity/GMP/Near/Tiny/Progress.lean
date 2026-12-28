import GMP.Near.Tiny.Round

/-!
# The alternatives after one constant-cost table inspection
-/

namespace GMP.Near.Tiny

variable {E : Type}

def ongoing (a : Site) (S : Bins.Snapshot E) (j : ℕ) (s : Pair) :=
  a.State S j s.1 s.2

def done (a : Site) (S : Bins.Snapshot E) (j : ℕ) (P : ℕ → Prop) (s : Pair) :=
  a.Local S s.1 ∧ Union.Result (a.wanted P S j) s.2

def potential (a : Site) (s : Pair) := a.remaining s.1 s.2
def balance (a : Site) (s : Pair) := a.debt s.1

def Progress (a : Site) (S : Bins.Snapshot E) (j : ℕ) (P : ℕ → Prop) (s : Pair)
    (z : Pair × Bool) :=
  if z.2 then done a S j P z.1 ∧ balance a z.1 ≤ potential a s
  else ongoing a S j z.1 ∧ potential a z.1 < potential a s

variable {S : Bins.Snapshot E} {b : Bins.Access E} {v : Incoming E} {x s i : ℕ}
    {f : Filter} {P : ℕ → Prop} {r : Reply}

theorem end_progress {a : Site} {j out : ℕ} (h : a.State S j s x)
    (ok : Union.Result (a.wanted P S j) out) :
    Progress a S j P (s,x) ((s,out),true) :=
  ⟨⟨h.maintained,ok⟩,Nat.le_add_right _ _⟩

theorem inspect_progress (live : Reads (place v) S b (payload v) (ref v))
    (h : (place v).State S (ref v) s x) (t : (place v).Tests f P)
    (verdict : Verdict (place v).d (message f s x) r) :
    Progress (place v) S (ref v) P (s,x) (inspect b v s x r) := by
  rcases verdict with ⟨miss,no⟩|⟨i,pick⟩
  · simp only [inspect,miss,ite_true]
    exact end_progress h (h.miss t no)
  have hi := (h.hit t pick).1
  have name : (Short.name v.2.2.1.1.2 (owner v) i).1 = (place v).row i := rfl
  unfold inspect
  rw [pick.index,Nat.add_sub_cancel]
  simp only [Nat.succ_ne_zero,ite_false,name]
  split
  next valid =>
    split
    next allowed => exact end_progress h (h.accept t pick ⟨(live.live i hi).mp valid,(live.permits i hi).mp allowed⟩)
    next bad =>
      have blocked : 0 < ref v ∧ S.color ((place v).row i) = S.key (ref v) := by
        have no := mt (live.permits i hi).mpr bad
        push Not at no
        exact ⟨Nat.pos_of_ne_zero no.1,no.2⟩
      exact h.forbid t pick blocked
  next gone => exact h.stale t pick (mt (live.live i hi).mpr gone)

end GMP.Near.Tiny
