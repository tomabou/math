import FastLDMI.Window.Warm.Protect

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}

/-- A retained old lead either enters the new tape without ever acting as
a correction source, or is the pivot of an old pin that has turned full. -/
def Hold (E D : Data V K) (s : State V K) (i : V) :=
  Protected D s i ∨ (E.hub i = i ∧ s.mode i = .full)

theorem Hold.advance (x : Hold E D s i) (v : s.Valid M) (u : Evolve D s t) : Hold E D t i :=
  x.imp (fun a => a.advance v u) fun b => ⟨b.1,u.full v b.2⟩

def Kept (C : Clerk V K) (z : Trace V) (E D : Data V K) (s : State V K)
    (u : Marks V) (n : ℕ) :=
  ∀ i, z.on i → z.stamp i ≤ n → C.burst i = false →
    (Protected D s i ∧ 0 < s.stamp i ∧ u.slot i = z.stamp i) ∨
    (E.hub i = i ∧ s.mode i = .full)

theorem Kept.advance {u₁ : Marks V} (x : Kept C z E D s u n) (v : s.Valid M)
    (a : (C.plan z E).FirstUp n i) (p : i ∉ P) (b : Evolve D s t)
    (g : (C.plan z E).Slice s t i u.slot u₁.slot)
    (y : C.burst i = false → Hold E D t i)
    (w : Settled M s P) (l : Settled M t (P ∪ C.grants z i)) :
    Kept C z E D t u₁ (z.stamp i) := by
  intro j z₀ e r
  rcases a.past j z₀ e with h|h
  · subst j
    rcases y r with k|k
    · have h : i ∈ P ∪ C.grants z i := by simp [Clerk.couple _ _ r]
      have m := l.ready h k.1
      exact .inl ⟨k,m,g.new _ (b.persists.fresh _ m (fun t => p (w.lead _ t)))⟩
    exact .inr k
  rcases x j z₀ h r with ⟨k,d,z⟩|⟨e,t⟩
  · exact .inl ⟨k.advance v b,b.persists.grow d,(g.old _ d).trans z⟩
  exact .inr ⟨e,b.full v t⟩

namespace Front
variable {y : Notebook V K}
    (h : Front C z E M q c p κ n P R s y) (α : (C.plan z E).FirstUp n i)
include h α

theorem untouched (j : V) (k : 0 < s.stamp j) : s.side j ≠ i :=
  fun e => h.absent α.higher (e ▸ h.clean.side _ k)

theorem active_hold (a : C.burst i = false) (x : s.active i) : Hold E D s i := by
  by_cases l : E.hub i = i
  · cases b : s.mode i with
    | off => exact (x b).elim
    | pin => exact .inl ⟨.inl ⟨b,(h.book.protect _ a).1.trans l⟩,h.untouched α⟩
    | full => exact .inr ⟨l,b⟩
  have f : s.mode i = .full := by
    have q := h.nonpin α a l
    cases e : s.mode i
    · exact (x e).elim
    · exact (q e).elim
    rfl
  have u := h.operating.region.active _ x
  exact .inl ⟨.inr ⟨f,fun e => h.absent α.higher (e ▸ u)⟩,h.untouched α⟩

theorem woken_hold (a : C.burst i = false) (off : s.mode i = .off) :
    Hold E D (s.wake D (z.target i)) i := by
  have u : z.on i := α.active
  have e := h.book.ordered.assigned _ u
  have b := h.book.protect _ ((h.book.same e).trans a)
  have j := (h.book.protect _ a).1.trans (e.symm.trans b.1.symm)
  obtain ⟨k,v⟩ := h.clean.valid.new_state j
  by_cases m : E.hub i = i
  · by_cases t : s.seen (D.hub (z.target i)) = true
    · exact .inr ⟨m,by rw [v,State.kindOf,if_pos t]⟩
    exact .inl ⟨.inl ⟨by rw [v,State.kindOf,if_neg t],(h.book.protect _ a).1.trans m⟩,
      h.untouched α⟩
  have p := (h.book.ordered.cell i u).resolve_left m
  have x : D.hub (z.target i) = z.target i := b.1.trans (e.trans p)
  left
  refine ⟨?_,h.untouched α⟩
  rw [State.free,k,v,State.kindOf,State.keyOf,x]
  have yn := (h.old_parent α a off).1.2
  exact .inr ⟨if_pos yn,by rw [if_pos yn,← p]; exact m⟩

end Front

end
end FastLDMI.Gliding
