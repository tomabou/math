import FastLDMI.Unroll.Step
import FastLDMI.Pulse.Sum

/-! # Scanning for a topmost fork in one pass -/
open Matrix Finset LDMI
namespace FastLDMI.Unroll
open Arbor Pulse
noncomputable section

abbrev Candidate (V K : Type) := V × Payload V K

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K] {x : Stripe V K}

def peek (x : Stripe V K) (i : V) : Pulse (Option (Candidate V K)) := do
  let m ← ref x.m
  let h ← read m i
  let a ← ref x.nodes
  let t ← read a h
  let p ← eval (K:=K) (.atom .unpack) t
  view p (fun _ => ref none) (fun u =>
    view u (fun _ => ref none) fun z => do
      let q ← join h z
      let q' ← ref q
      ref (some q'))

omit [DecidableEq V] in
theorem peek_spec (x : Stripe V K) (i : V) :
    (peek x i).time ≤ 64 ∧
    (peek x i).val = (match x.nodes (x.m i) with
      | .fork l f b a => some (x.m i,l,f,b,a)
      | _ => none) := by
  simp only [peek,bind_time,bind_val,ref_val,ref_time,Pulse.read,eval]
  cases x.nodes (x.m i) <;> refine ⟨?_, rfl⟩ <;> simp [Micro.Code.time,Micro.Atom.time,view,unpack,Sum.elim,Pulse.join]

def prefer {A : Type} (a b : Option A) : Pulse (Option A) :=
  Pulse.cases a (fun _ => ref b) (fun _ => ref a)

def search (d : Axis V) (x : Stripe V K) := roll d.indices (peek x) none prefer

omit [DecidableEq V] in
theorem search_le (d : Axis V) (x : Stripe V K) :
    (search d x).time ≤ 3 + d.len * 74 := by
  apply roll_le (n:=64) (m:=4) _ _ _ (fun i => (peek_spec x i).1)
  intro a b; cases a <;> exact le_rfl

def Hit (x : Stripe V K) (z : Candidate V K) :=
  x.m z.1 = z.1 ∧ x.nodes z.1 = .fork z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

omit [DecidableEq V] in
theorem search_spec (d : Axis V) (h : ∀ i, x.m (x.m i) = x.m i) :
    match (search d x).val with
    | none => Bottom x
    | some z => Hit x z := by
  rw [search,roll_val]
  suffices ∀ l : List V, match l.foldr (fun i b => (prefer (peek x i).val b).val) none with
    | none => ∀ i ∈ l, ∀ k f b a, x.nodes (x.m i) ≠ .fork k f b a
    | some z => Hit x z by
      have v := this d.indices
      split at v
      · exact fun i => v i (d.contains i)
      exact v
  intro l; induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons,(peek_spec x i).2]
    cases e : x.nodes (x.m i) with
    | fork k f b a => exact ⟨h i,e⟩
    | point | pair =>
      split at ih <;> rename_i eq <;> rw [eq]
      · intro j v; rcases List.mem_cons.mp v with rfl|m
        · simp [e]
        exact ih j m
      exact ih
end
end FastLDMI.Unroll
