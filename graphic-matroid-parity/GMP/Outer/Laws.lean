import GMP.Outer.Ledger

/-!
# Local scalar implementation obligations

These conditions are imposed only at actual admissible inputs. In
particular, the short calls have length at least three and at most the
square root of the dimension. The long calls have no shorter gain.
No layer schedule, total number of calls or global cost is assumed.
-/

namespace GMP.Outer

open GMP.Driver UMP

variable {n m c k : ℕ} {C : ℝ} {G : Instance (Fin n) (Fin m)} {p : Backend}
variable {s : Selection m}

def board (G : Instance (Fin n) (Fin m)) (s : Selection m) : Board :=
  (GMP.encode G,GMP.mask s)

def response (G : Instance (Fin n) (Fin m)) (s : Selection m) :
    Option (Selection m) → Packet
  | none => (board G s,true)
  | some t => (board G t,false)

def spanLength (n : ℕ) (s : Selection m) : Option (Selection m) → ℕ
  | none => n
  | some t => distance s t

def Short (n k : ℕ) := 0 < k ∧ Driver.dist k ≤ Nat.sqrt n

structure Laws (p : Backend) (G : Instance (Fin n) (Fin m)) (c : ℕ) (C : ℝ) : Prop where
  vertices : 0 < n
  labels : 0 < m
  nonnegative : 0 ≤ C
  table : ∀ k s, Short n k → Lower G.matrix s (Driver.dist k) →
    let call := p.table.run (params n (Driver.dist k),board G s)
    ∃ o : Outcome m,
      TableLaw G.matrix (Policy.K n k) (Policy.cap n k) k s o ∧
      call.1 = (board G o.chosen,o.entry.full) ∧
      (call.2 : ℝ) ≤ C * rate n m c (Driver.dist k)
  probe : ∀ k s, Short n k → Lower G.matrix s (Driver.dist k) →
    let call := p.probe.run (Driver.dist k,board G s)
    call.1.1 = board G s ∧ (call.1.2 = true ↔ Hit G.matrix k s) ∧
    (call.2 : ℝ) ≤ C * Time.search n m (Driver.dist k)
  next : ∀ s, Lower G.matrix s (Nat.sqrt n + 1) →
    let call := p.next.run (board G s)
    ∃ r, NextSpec G.matrix s r ∧ call.1 = response G s r ∧
      (call.2 : ℝ) ≤ C * Time.search n m (spanLength n s r)

/-- Common coefficient after accounting for two calls, test instructions
and the entire layer setup. -/
def factor (C : ℝ) := 2*C + 55000

theorem factor_nonneg (hc : 0 ≤ C) : 0 ≤ factor C := by unfold factor; positivity

structure VisitLaw (G : Instance (Fin n) (Fin m)) (k : ℕ) (s : Selection m)
    (o : Outcome m) (stop : Bool) : Prop where
  table : TableLaw G.matrix (Policy.K n k) (Policy.cap n k) k s o
  progress : stop = false → 0 < o.entry.wins
  advance : stop = true → Lower G.matrix o.chosen (Driver.dist (k+1))

theorem after_full (p : Backend) (ℓ : ℕ) (b : Board) :
    afterTable p ℓ (b,true) = ((b,false),1) := rfl

theorem after_probe (p : Backend) (ℓ : ℕ) (b : Board) :
    let q := p.probe.run (ℓ,b)
    afterTable p ℓ (b,false) = ((q.1.1,!q.1.2), q.2+4) := by
  simp [afterTable,Cost.branch,Cost.ret,Cost.bind,Cost.neg]

theorem Laws.visit (h : Laws p G c C) (range : Short n k) (hs : Lower G.matrix s (Driver.dist k)) :
    let z := Outer.visit p (params n (Driver.dist k)) (board G s)
    ∃ o stop, VisitLaw G k s o stop ∧ z.1 = (board G o.chosen,stop) ∧
      (z.2 : ℝ) + 3 ≤ (2*C+8) * rate n m c (Driver.dist k) := by
  obtain ⟨o,law,out,base⟩ := h.table k s range hs
  have one := one_rate h.vertices h.labels c (Driver.dist k)
  have hC := h.nonnegative
  have extra : 0 ≤ C * rate n m c (Driver.dist k) :=
    mul_nonneg hC (zero_le_one.trans one)
  have lower := law.move.lower hs
  rw [Outer.visit,Cost.bind,out,show (params n (Driver.dist k)).1 = Driver.dist k from rfl]
  cases full : o.entry.full with
  | true =>
    rw [after_full]
    refine ⟨o,false,⟨law,?_,by simp⟩,rfl,?_⟩
    · intro _
      rw [law.reached full]
      exact Policy.cap_pos _ _
    · dsimp only
      push_cast
      linarith only [base,one,extra]
  | false =>
    obtain ⟨back,test,probe⟩ := h.probe k o.chosen range lower
    have bound := probe.trans (mul_le_mul_of_nonneg_left (search_rate n m c (Driver.dist k)) hC)
    rw [after_probe,back]
    refine ⟨o,_,⟨law,?_,?_⟩,rfl,?_⟩
    · intro yes
      obtain ⟨v,hv,len⟩ := test.mp (by simpa using yes)
      have residual := law.residual full 1 v (Tight.of_gain hv len)
      by_contra ne
      rw [Nat.eq_zero_of_not_pos ne,zero_mul] at residual
      omega
    · intro no
      apply lower.advance
      intro hit
      rw [test.mpr hit] at no
      contradiction
    · dsimp only
      push_cast
      linarith only [base,bound,one]

end GMP.Outer
