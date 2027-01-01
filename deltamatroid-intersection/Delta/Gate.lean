module

public import Delta.Sample

/-! Finite binary decision trees for discrete data. Every node reads one
weight, twist entry or fair bit and performs one comparison. The leaves
are static continuations. In particular they do not contain functions of
the input. -/
@[expose] public section

namespace Delta
open Finset
noncomputable section

inductive Question (E J : Type*) where
  | weight (i : E) (k : ℤ)
  | left (i : E)
  | right (i : E)
  | coin (j : J)

inductive Gate (E J Y : Type*) where
  | done (y : Y)
  | ask (q : Question E J) (yes no : Gate E J Y)

variable {E J Y Z : Type*} [DecidableEq E]

/-- Finite subsets in input and in the static leaves are stored as
membership arrays. This specifies their representation at the interface. -/
def membership (S : Finset E) : E → Bool := fun i => decide (i ∈ S)

def Question.get (b : Board E) (x : J → Bool) : Question E J → Bool
  | .weight i k => decide (b.w i = k)
  | .left i => decide (i ∈ b.S)
  | .right i => decide (i ∈ b.T)
  | .coin i => x i

/-- A question reads one scalar and makes one comparison. -/
def Question.probe (b : Board E) (x : J → Bool) : Question E J → Timed Bool
  | .weight i k => (Timed.tick (b.w i)).bind fun w => Timed.tick (decide (w = k))
  | .left i => (Timed.tick (membership b.S i)).bind fun v => Timed.tick (decide (v = true))
  | .right i => (Timed.tick (membership b.T i)).bind fun v => Timed.tick (decide (v = true))
  | .coin j => (Timed.tick (x j)).bind fun v => Timed.tick (decide (v = true))

theorem Question.probe_eq (b : Board E) (x : J → Bool) (q : Question E J) :
    q.probe b x = ⟨q.get b x,2⟩ := by
  cases q with
  | weight => rfl
  | left => simp [Question.probe,Question.get,membership,Timed.bind,Timed.tick]
  | right => simp [Question.probe,Question.get,membership,Timed.bind,Timed.tick]
  | coin j => cases h : x j <;> simp [Question.probe,Question.get,Timed.bind,Timed.tick,h]

namespace Gate

def bind (p : Gate E J Y) (f : Y → Gate E J Z) : Gate E J Z :=
  match p with
  | .done y => f y
  | .ask q l r => .ask q (l.bind f) (r.bind f)

def read (q : Question E J) : Gate E J Bool := .ask q (.done true) (.done false)

def run (p : Gate E J Y) (b : Board E) (x : J → Bool) : Timed Y :=
  match p with
  | .done y => Timed.ret y
  | .ask q l r =>
    (q.probe b x).bind fun t => if t then l.run b x else r.run b x

theorem bind_run (p : Gate E J Y) (f : Y → Gate E J Z) (b) (x) :
    (p.bind f).run b x = (p.run b x).bind fun y => (f y).run b x := by
  induction p with
  | done y => simp [bind,run,Timed.ret,Timed.bind]
  | ask q l r ih jh =>
    cases h : q.get b x <;> simp [bind,run,Question.probe_eq,Timed.bind,h,ih,jh,Nat.add_assoc]

theorem read_run (q : Question E J) (b) (x) : (read q).run b x = ⟨q.get b x,2⟩ := by
  cases h : q.get b x <;> simp [read,run,Question.probe_eq,Timed.ret,Timed.bind,h]

/-- Unrolled sequence testing 0, -0, 1, -1, ... up to the cap.
A matching branch stops the sequence. -/
def locate (e : E) (k : ℕ) : ℕ → Gate E J ℤ
  | 0 => .done 0
  | t+1 => .ask (.weight e k) (.done k)
      (.ask (.weight e (- (k:ℤ))) (.done (- (k:ℤ))) (locate e (k+1) t))

theorem locate_run (b : Board E) (x : J → Bool) (e : E) (k t : ℕ)
    (h₁ : k ≤ (b.w e).natAbs) (h₂ : (b.w e).natAbs < k+t) :
    let u := (locate e k t).run b x
    u.value = b.w e ∧ u.cost ≤ 4*((b.w e).natAbs+1-k) := by
  induction t generalizing k with
  | zero => omega
  | succ t ih =>
    by_cases hp : b.w e = (k:ℤ)
    · simp [locate,run,Question.probe_eq,Timed.ret,Question.get,Timed.bind,hp]
    by_cases hn : b.w e = -(k:ℤ)
    · have hk : k ≠ 0 := by omega
      simp [locate,run,Question.probe_eq,Timed.ret,Question.get,Timed.bind,hn,hk]
    have hh := ih (k+1) (by omega) (by omega)
    simp only [locate,run,Question.probe_eq,Question.get,Timed.bind,hp,hn,decide_false,Bool.false_eq_true,↓reduceIte]
    exact ⟨hh.1,by have := hh.2; omega⟩

/-- Tabulation is a macro. The updates here label static branches and
disappear upon expansion by bind. -/
theorem gather {U : Type*} [Fintype U] [DecidableEq U] [Inhabited Y]
    (p : U → Gate E J Y) (f : Board E → (J → Bool) → U → Y)
    (cost : Board E → U → ℕ) (ok : Board E → Prop)
    (h : ∀ b x i, ok b → ((p i).run b x).value = f b x i ∧ ((p i).run b x).cost ≤ cost b i) :
    ∃ q : Gate E J (U → Y), ∀ b x, ok b →
      (q.run b x).value = f b x ∧ (q.run b x).cost ≤ ∑ i, cost b i := by
  suffices aux : ∀ s : Finset U, ∃ q : Gate E J (U → Y), ∀ b x, ok b →
      (∀ i ∈ s, (q.run b x).value i = f b x i) ∧ (q.run b x).cost ≤ ∑ i ∈ s, cost b i by
    obtain ⟨q,hq⟩ := aux univ
    exact ⟨q,fun b x hb => ⟨funext fun i => (hq b x hb).1 i (mem_univ _),(hq b x hb).2⟩⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨.done default,fun _ _ _ => by simp [run,Timed.ret]⟩
  | @insert i s hi ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨(p i).bind fun a => q.bind fun y => .done (Function.update y i a),?_⟩
    intro b x hb
    obtain ⟨v,c⟩ := h b x i hb
    obtain ⟨u,g⟩ := hq b x hb
    rw [bind_run]
    simp only [Timed.bind,bind_run,run,Timed.ret,Nat.add_zero,sum_insert hi,v]
    refine ⟨?_,Nat.add_le_add c g⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simp
    · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)),u j hj]

end Gate
end
end Delta
