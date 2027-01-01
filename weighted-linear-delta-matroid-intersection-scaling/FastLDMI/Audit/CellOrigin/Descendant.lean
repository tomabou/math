import FastLDMI.Audit.CellOrigin.Replay
import FastLDMI.Unroll.Tape

/-!
# Provenance through a later paid unrolling

Descendants may refer to snapshots superseded at the root. The induction
tracks all children of every fork. It needs neither valid prices nor
a correctness result for the downstream use of the event.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}

inductive Inside (b : Bed V K) : Twig V K → Prop where
  | root (l f y) : Inside b (.fork l f b y)
  | child {y : V → Twig V K} (i : V) (h : Inside b (y i)) (l f a) :
    Inside b (.fork l f a y)

def Stored (b : Bed V K) (x : Stripe V K) := ∃ i, Inside b (x.nodes i)

theorem Instruction.capture_min {d : Axis V} {X : Matrix V V K} {y : Stripe V K}
    (p : Instruction V K) : 7 ≤ p.ticks d X y := by
  unfold Instruction.ticks
  cases p <;> simp only [Instruction.control] <;> omega

theorem History.locate {d : Axis V} {X : Matrix V V K} {initial x : Stripe V K}
    {b : Bed V K} {n t : ℕ} (h : History d X initial n x t) (e : Stored b x) :
    Stored b initial ∨
    ∃ j s y, j < n ∧ s+7 ≤ t ∧ History d X initial j y s ∧ b = held X y := by
  induction h with
  | seed => exact .inl e
  | @append n y t h p ih =>
    have transfer (w : Stored b y) :
        Stored b initial ∨
        ∃ j s u, j < n+1 ∧ s+7 ≤ t+p.ticks d X y ∧
          History d X initial j u s ∧ b = held X u := by
      rcases ih w with z | ⟨j,s,u,r,a,f,g⟩
      · exact .inl z
      exact .inr ⟨j,s,u,by omega,by omega,f,g⟩
    obtain ⟨i,z⟩ := e
    rw [Instruction.next] at z
    split at z
    · rw [Instruction.parent] at z
      cases z with
      | root => exact .inr ⟨n,t,y,by omega,Nat.add_le_add_left p.capture_min _,h,rfl⟩
      | child i a => exact transfer ⟨i,a⟩
    exact transfer ⟨i,z⟩

namespace Later

variable [DecidableEq K]

omit [DecidableEq V] in
theorem found (v : Axis V) (x : Stripe V K) (z : Candidate V K) (e : (search v x).val = some z) :
    x.nodes z.1 = .fork z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  rw [search,roll_val] at e
  generalize v.indices = l at e
  induction l with
  | nil => cases e
  | cons i l ih =>
    rw [List.foldr_cons,(peek_spec x i).2] at e
    cases b : x.nodes (x.m i) with
    | point => rw [b] at e; exact ih e
    | pair _ _ => rw [b] at e; exact ih e
    | fork t f y a =>
      rw [b] at e
      change some (x.m i,t,f,y,a) = some z at e
      have := Option.some.inj e
      subst z
      exact b

variable [Fintype V]

omit [DecidableEq K] [Field K] [Fintype V] in
theorem old {x : Stripe V K} {i : V} {l : ℤ} {f : V → K} {b : Bed V K}
    {a : V → Twig V K} {u : Bed V K} (p : x.nodes i = .fork l f b a)
    (e : Stored u (opening x i b a)) : Stored u x := by
  obtain ⟨j,w⟩ := e
  simp only [opening] at w
  split at w
  · exact ⟨i,by rw [p];exact .child j w _ _ _⟩
  exact ⟨j,w⟩

theorem scan (d : Axis V) (n : ℕ) (x : Stripe V K) (r : List (Event V K)) (o : Event V K)
    (e : o ∈ (Unroll.extract d n x r).val.2) : Stored o.low x ∨ o ∈ r := by
  induction n generalizing x r with
  | zero => exact .inr e
  | succ n ih =>
    rw [Unroll.extract,bind_val,bind_val,cases_val] at e
    cases z : (search d x).val with
    | none => rw [z] at e; exact .inr e
    | some a =>
      rcases a with ⟨i,l,f,b,a⟩
      have w : x.nodes i = .fork l f b a := found d x _ z
      rw [z] at e
      simp only [bind_val,pop_val,Pulse.fst,Pulse.snd,Pulse.cons] at e
      rcases ih (opening x i b a) (Unroll.emit x i l f b :: r) e with h|h
      · exact .inl (old w h)
      rcases List.mem_cons.mp h with rfl|p
      · exact .inl ⟨i,by rw [w];exact .root _ _ _⟩
      exact .inr p

theorem event {d : Axis V} {X : Matrix V V K} {initial x : Stripe V K}
    {n t : ℕ} (h : History d X initial n x t)
    (o : Event V K) (e : o ∈ (unroll d (base X x)).val.2) :
    Stored o.low initial ∨
    ∃ j s y, j < n ∧ s+7 ≤ t ∧ History d X initial j y s ∧ o.low = held X y :=
  h.locate ((scan d d.len x [] o e).resolve_right (by simp))

end Later

end
end FastLDMI.Audit.CellOrigin
