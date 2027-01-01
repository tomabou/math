import FastLDMI.Hunt.Trial

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

structure Sound (M : Model D) (C : Finset V) (q : V → ℤ) (c : ℤ) (s : State V K) : Prop where
  valid : s.Valid M
  grade : s.Graded q c
  stable : s.Stable D
  scope : Local s C

def Queued (D : Data V K) (s : State V K) (l : List V) :=
  ∀ i, s.waits D i → i ∈ l

def Invariant (M : Model D) (C : Finset V) (q : V → ℤ) (c : ℤ) (x : Work V K) :=
  ∃ s, Sound M C q c s ∧ View s x.1 ∧ Queued D s x.2

def Done (M : Model D) (C : Finset V) (q : V → ℤ) (c : ℤ) (t : State V K) :=
  ∃ s, Sound M C q c s ∧ View s t ∧ s.Finished D

def rankOf (D : Data V K) (C : Finset V) (h : V) (x : Work V K) :=
  coins D C h x.1 x.2

def Progress (M : Model D) (C : Finset V) (q : V → ℤ) (c : ℤ) (h : V)
    (x : Work V K) (r : Pulse (Result V K)) :=
  match r.val with
  | .inl z => Done M C q c z ∧ r.time+11 ≤ 4096*rankOf D C h x
  | .inr y => Invariant M C q c y ∧ r.time+12+4096*rankOf D C h y ≤ 4096*rankOf D C h x

theorem boot (m : M.Facts) (C : Finset V) (q : V → ℤ) (c : ℤ) (p : List V) :
    Invariant M C q c (initial D,p) := by
  have e (i) : ¬(initial D).active i := fun b => b rfl
  have g : (initial D).Graded q c := ⟨fun i h => (e i h).elim,
    fun i h => (Nat.lt_irrefl 0 h).elim⟩
  exact ⟨initial D,⟨initial_valid m,g,fun _ _ _ => rfl,fun _ _ => rfl⟩,
    View.refl _,fun i h => (e i h.active).elim⟩

theorem Sound.next (z : Sound M C q c s) (r : Range D C)
    (f : Priced D q c) (e : s.Next D (some t)) : Sound M C q c t :=
  ⟨(z.valid.advance e).1,z.grade.next f z.valid e,z.stable.next z.valid e,
    z.scope.next r z.valid e⟩

theorem Sound.queue (z : Sound M C q c s) (u : Order C l) : Queued D s l :=
  fun i h => (u.mem i).mpr (z.scope.live h.active)

theorem drop (z : Queued D s (i::l)) (p : ¬s.waits D i) : Queued D s l := by
  intro j b
  exact (List.mem_cons.mp (z j b)).resolve_left (fun e => p (e ▸ b))

theorem drop_after (z : Queued D s (i::l)) : Queued D (s.commit D i) l := by
  intro j b
  by_cases e : j = i
  · subst j
    have := b.1
    rw [State.stamp_new] at this; omega
  have a := b.1
  rw [State.stamp_old e] at a
  exact (List.mem_cons.mp (z j ⟨a,b.2⟩)).resolve_left e

theorem progress_next {s' t' : State V K} {l' : List V} {r : Pulse (Result V K)}
    (w : View s t) (y : Sound M C q c s') (e : View s' t') (b : Queued D s' l')
    (p : r.val = .inr (t',l')) {cost : ℕ}
    (f : r.time+12 ≤ 4096*cost) (a : cost + coins D C h s' l' ≤ coins D C h s l) :
    Progress M C q c h (t,l) r := by
  rw [Progress,p]
  refine ⟨⟨s',y,e,b⟩,?_⟩
  simp only [rankOf,← w.coins,← e.coins]
  omega

variable {p b : List V}
structure Setup (D : Data V K) (o : V → V → Pulse K) (C : Finset V) (h : V)
    (p b : List V) (q : V → ℤ) (c : ℤ) : Prop where
  range : Range D C
  prices : Priced D q c
  reader : Reads D o
  major : Order C p
  minor : Order (small D C h) b


end
end FastLDMI.Hunt.Code
