import FastLDMI.Unroll.Batch

/-! # Producing the tape by fuel-bounded descent -/
open Matrix Finset LDMI
namespace FastLDMI

namespace Pulse
variable {A B : Type}

theorem cases_time (o : Option A) (f : Unit → Pulse B) (g : A → Pulse B) :
    (cases o f g).time = 3 + match o with
      | none => (f ()).time
      | some y => (g y).time := by cases o <;> rfl

theorem cases_val (o : Option A) (f : Unit → Pulse B) (g : A → Pulse B) :
    (cases o f g).val = match o with
      | none => (f ()).val
      | some y => (g y).val := by cases o <;> rfl
end Pulse

namespace Unroll
open Arbor Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {x : Stripe V K} {D : Finset V} {P : Input V K} {L : Matrix V V K}

def extract (d : Axis V) : ℕ → Stripe V K → List (Event V K) →
    Pulse (Stripe V K × List (Event V K))
  | 0, y, r => do
    let _ ← ref 0
    Pulse.join y r
  | n+1, y, r => do
    let k ← minus (n+1) 1
    let w ← search d y
    Pulse.cases w (fun _ => Pulse.join y r) fun z => do
      let p ← pop d y z
      let y' ← fst p
      let e ← snd p
      let r' ← Pulse.cons e r
      let _ ← ref k
      extract d n y' r'

theorem extract_time (d : Axis V) (n : ℕ) (x : Stripe V K) (r : List (Event V K)) :
    (extract d n x r).time ≤ 160*(n+1)*(d.len+1) := by
  induction n generalizing x r with
  | zero =>
    rw [extract,bind_time]
    simp only [ref_time,Pulse.join]; omega
  | succ n ih =>
    rw [extract,bind_time,bind_time,cases_time]
    have t := search_le d x
    split
    · simp only [minus,Pulse.join]; nlinarith
    next z _ =>
      have h := pop_time d x z
      have i := ih (pop d x z).val.1 ((pop d x z).val.2 :: r)
      simp only [bind_time,minus,fst,snd,Pulse.cons,ref_time]
      nlinarith

variable [Fintype V]

omit [DecidableEq K] in
theorem full_bottom (v : Valid P D x L) (c : Fintype.card V ≤ count x) : Bottom x := by
  intro i l f b a e
  obtain ⟨M,o⟩ := v.opens (v.fixed i) e
  exact (not_lt_of_ge c) (lt_of_lt_of_le o.progress (count_le _))

theorem extract_spec (d : Axis V) (n : ℕ) (r : List (Event V K)) (p : Alt P.mat)
    (v : Valid P D x L) (c : Fintype.card V ≤ n + count x) :
    ∃ y M s, (extract d n x r).val = (y,s ++ r) ∧ s.length ≤ n ∧ Extracted P D y M s x L := by
  induction n generalizing x L r with
  | zero =>
    exact ⟨x,L,[],rfl,le_rfl,.nil v (full_bottom v (by omega))⟩
  | succ n ih =>
    simp only [extract,bind_val,cases_val]
    have u := search_spec d v.fixed
    cases t : (search d x).val with
    | none =>
      rw [t] at u
      exact ⟨x,L,[],rfl,Nat.zero_le _,.nil v u⟩
    | some z =>
      rcases z with ⟨h,l,f,b,a⟩
      rw [t] at u
      change Hit x (h,l,f,b,a) at u
      obtain ⟨M,o⟩ := v.opens u.1 u.2
      obtain ⟨y,N,s,e,j,w⟩ := ih (emit x h l f b :: r) (o.fresh p) (by
        have := o.progress; omega)
      refine ⟨y,N,s ++ [emit x h l f b],?_,by simp [j],.snoc w (.branch o)⟩
      simpa only [pop_val,Pulse.fst,Pulse.snd,Pulse.cons,List.append_assoc,
        List.cons_append,List.nil_append] using e

def unroll (d : Axis V) (x : Store V K) := do
  let b ← ref x.toBed
  let i ← ref b.m
  let j ← ref b.q
  let k ← ref x.nodes
  let y ← ref (Stripe.mk i j k)
  let n ← ref d.len
  extract d n y []

theorem verified (d : Axis V) {x : Store V K} {Q : Input V K}
    (a : PivotAt P Q x.q D) (v : Forest P All x L) :
    let u := unroll d x
    (∃ M, Extracted P D u.val.1 M u.val.2 (stripe x) L) ∧
      u.val.2.length ≤ Fintype.card V ∧ u.time ≤ 172*(d.len+1)^2 := by
  obtain ⟨y,M,s,e,j,w⟩ := extract_spec d d.len [] a.old (initial a v) (by rw [d.length_eq]; omega)
  have t := extract_time d d.len (stripe x) []
  rw [List.append_nil] at e
  dsimp only [unroll,bind_time,ref_time,bind_val,ref_val]
  simp only [← Nat.add_assoc]
  change (∃ M, Extracted P D (extract d d.len (stripe x) []).val.1 M
      (extract d d.len (stripe x) []).val.2 (stripe x) L) ∧
      (extract d d.len (stripe x) []).val.2.length ≤ _ ∧
      12+(extract d d.len (stripe x) []).time ≤ _
  rw [e]
  exact ⟨⟨M,w⟩,j.trans_eq d.length_eq,by nlinarith⟩

end
end Unroll
end FastLDMI
