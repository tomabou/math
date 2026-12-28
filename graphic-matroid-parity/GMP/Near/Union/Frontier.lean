import GMP.Near.Union.Credit

/-!
# Meaning of the explicit search stack

A pending visit represents the entire remaining set under its node.
A closing frame contributes nothing to the answer. It certifies that
any answer below its node must first be found in the prefix before
that frame. The rank condition prevents an unfinished node from
being closed twice in a single descent, even with shared children.
-/

namespace GMP.Near.Union

open GMP.Cluster GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Action := Bool × ℕ
abbrev Work := List Action

def visit (u : ℕ) : Action := (false,u)
def close (u : ℕ) : Action := (true,u)

def fork (g : Graph) (u : ℕ) (p : Work) : Work :=
  visit (children g u).1 :: visit (children g u).2 :: close u :: p

def active (p : Work) := p.countP Prod.fst

variable {E : Type}

def Pending (W : World E) (c : Call) (p : Work) (i : ℕ) :=
  ∃ u, visit u ∈ p ∧ W.Wants c.1 c.2.2 u i

def Lower (W : World E) (t : ℕ) (p : Work) :=
  ∀ e ∈ p, e.2 ≠ 0 → W.rank e.2 < t

structure Guard (W : World E) (c : Call) (a : Cache) (p : Work) (u : ℕ) : Prop where
  valid : Valid (count W.g) u
  smaller : Lower W (W.rank u) p
  unknown : ¬Blocked W c.2.2 (tag W.g a c.1 u)
  remains : ∀ i, W.Wants c.1 c.2.2 u i → Pending W c p i

def Deferred (W : World E) (c : Call) (a : Cache) (p : Work) :=
  ∀ q u t, p = q ++ close u :: t → Guard W c a q u

structure Frontier (W : World E) (c : Call) (a : Cache) (p : Work) : Prop where
  nodes : ∀ e ∈ p, e.2 ≠ 0 → Valid (count W.g) e.2
  deferred : Deferred W c a p
  exact : ∀ i, W.Wants c.1 c.2.2 c.2.1 i ↔ Pending W c p i

variable {W : World E} {a : Cache} {c : Call} {p q t : Work} {l u v d i H : ℕ}
    {e : Action}

theorem pending_nil (W : World E) (c : Call) (i : ℕ) : ¬ Pending W c [] i := by
  rintro ⟨_,h,_⟩
  contradiction

theorem pending_visit :
    Pending W c (visit u :: p) i ↔ W.Wants c.1 c.2.2 u i ∨ Pending W c p i := by
  constructor
  · rintro ⟨v,hv,w⟩
    rcases List.mem_cons.mp hv with eq|mem
    · have : v = u := congrArg Prod.snd eq
      exact .inl (this ▸ w)
    exact .inr ⟨_,mem,w⟩
  rintro (w|⟨v,mem,w⟩)
  · exact ⟨_,.head _,w⟩
  exact ⟨_,.tail _ mem,w⟩

theorem pending_close : Pending W c (close u :: p) i ↔ Pending W c p i := by
  constructor
  · rintro ⟨v,hv,w⟩
    rcases List.mem_cons.mp hv with eq|mem
    · simp [visit,close] at eq
    exact ⟨_,mem,w⟩
  rintro ⟨v,mem,w⟩
  exact ⟨_,.tail _ mem,w⟩

theorem Lower.tail (h : Lower W H (e::p)) : Lower W H p :=
  fun _ hx => h _ (.tail _ hx)

theorem Lower.push (h : Lower W H p) (bound : e.2 ≠ 0 → W.rank e.2 < H) :
    Lower W H (e::p) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|mem
  · exact bound
  exact h _ mem

theorem Deferred.before (h : Deferred W c a (p++q)) : Deferred W c a p := by
  intro l u t eq
  exact h l u (t++q) (by rw [eq,List.append_assoc,List.cons_append])

theorem Deferred.top (h : Deferred W c a (close u::p)) : Guard W c a [] u :=
  h [] u p rfl

theorem Guard.failed (h : Guard W c a [] u) : ∀ i, ¬ W.Wants c.1 c.2.2 u i :=
  fun i w => pending_nil _ _ _ (h.remains i w)

theorem initial (W : World E) {c : Call} (hc : W.Legal c) (a : Cache) :
    Frontier W c a [visit c.2.1] := by
  refine ⟨?_,?_,?_⟩
  · intro e he _
    rw [List.mem_singleton.mp he]
    exact hc.2.1
  · intro p u t eq
    have mem : close u ∈ [visit c.2.1] := eq.symm ▸ List.mem_append_right p (List.Mem.head t)
    exact absurd (List.mem_singleton.mp mem) (by simp [close,visit])
  intro i
  rw [pending_visit,or_iff_left (pending_nil W c i)]

theorem Frontier.none (p : Frontier W c a []) : W.Answer c 0 := by
  rw [World.Answer,Result,ite_eq_left rfl]
  exact fun i ok => pending_nil _ _ _ ((p.exact _).mp ok)

theorem Frontier.success (h : Frontier W c a (visit u::p)) (hu : Valid (count W.g) u)
    (r : ℕ) (nz : r ≠ 0) (ok : Result (W.At (c.1,u,c.2.2)) r) : W.Answer c r := by
  rw [Result,ite_eq_right nz] at ok
  rw [World.Answer,Result,ite_eq_right nz,h.exact,pending_visit]
  exact .inl ((W.fork _ _ (Nat.ne_of_gt hu.1) _).mpr (.inl ok))

end GMP.Near.Union
