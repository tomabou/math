import FastLDMI.Tier.Traverse.Choose
import FastLDMI.Tier.Traverse.Layers

/-! # Fuel-bounded descent, with chronological output from bottom to top -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Traverse
open Polar Arbor Unroll Inventory Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}

variable {x y : State V K} {t : Policy} {z : View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}


inductive Walk (t : Policy) (y : State V K) (p q : ℕ) :
    List (Entry V K) → State V K → ℕ → ℕ → Prop
  | nil (v : Valid t y p q) (stop : Stop t y) : Walk t y p q [] y p q
  | snoc {x a b h l z c d es}
      (path : Walk t y p q es (descend x h l z) c d)
      (opened : Opened t x a b h l z)
      (columns : a = c+(withdraw x h z).1)
      (areas : b = d+(withdraw x h z).2) :
      Walk t y p q (es ++ [write x h l z]) x a b

variable {es : List (Entry V K)}

theorem Walk.bottom (m : Walk t y p q es x a b) : Valid t y p q ∧ Stop t y := by
  induction m with
  | nil u v => exact ⟨u,v⟩
  | snoc _ _ _ _ ih => exact ih

theorem Walk.top (m : Walk t y p q es x a b) : Valid t x a b := by
  cases m with
  | nil u _ => exact u
  | snoc _ v => exact v.valid

theorem Walk.length (m : Walk t y p q es x a b) :
    es.length + Unroll.count x.toStripe ≤ Unroll.count y.toStripe := by
  induction m with
  | nil => simp
  | snoc _ v _ _ ih =>
    have h := v.progress
    simp only [List.length_append,List.length_singleton]
    omega

section
omit [Field K] [DecidableEq V]

def Entry.charge (s : Entry V K) : ℕ × ℕ :=
  match s.frame with
  | none => (0,0)
  | some v =>
    let C := s.deck.part s.item.hub
    (1+width C v.disk,(size C)^2)

end

theorem charge_write (x : State V K) (h : V) (l : ℤ) (z : View V K) :
    (write x h l z).charge = withdraw x h z := rfl

theorem Walk.paid (m : Walk t y p q es x a b) :
    a = p+(es.map (fun s => s.charge.1)).sum ∧
    b = q+(es.map (fun s => s.charge.2)).sum := by
  induction m with
  | nil => simp
  | snoc _ _ c d ih =>
    simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,charge_write]
    constructor <;> omega

variable [DecidableEq K]

def takeStep (r : Axis V) (x : State V K) (v : Candidate V K) := do
  let h ← fst v
  let p ← snd v
  let l ← fst p
  let z ← load r x h p
  advance r x h l z

def scan (r : Axis V) (t : Policy) : ℕ → State V K → List (Entry V K) →
    Pulse (State V K × List (Entry V K))
  | 0, x, es => do
    let _ ← ref 0
    join x es
  | n+1, x, es => do
    let k ← minus (n+1) 1
    let z ← find r t x
    Pulse.cases z (fun _ => join x es) fun v => do
      let d ← takeStep r x v
      let y ← fst d
      let s ← snd d
      let es' ← Pulse.cons s es
      let _ ← ref k
      scan r t n y es'

section
omit [DecidableEq K]

theorem takeStep_val (r : Axis V) (x : State V K) (h : V) (l : ℤ)
    (f : V → K) (B : Bed V K) (c : V → Twig V K) :
    let z := (load r x h (l,f,B,c)).val
    (takeStep r x (h,l,f,B,c)).val = (descend x h l z,write x h l z) := by
  simp only [takeStep,bind_val,fst,snd,advance_val]

omit [Fintype V] in
theorem takeStep_time (r : Axis V) (x : State V K) (v : Candidate V K) :
    (takeStep r x v).time ≤ 368+r.len*165 := by
  have a := load_time r x v.1 v.2
  have b := advance_time r x v.1 v.2.1 (load r x v.1 v.2).val
  simp only [takeStep,bind_time,fst,snd]
  omega

theorem full_stop (r : Axis V) (u : Valid t x a b)
    (n : Fintype.card V ≤ Unroll.count x.toStripe) : Stop t x := by
  intro h l f B c e
  have w : Opened t x a b h l (load r x h (l,f,B,c)).val :=
    ⟨u,e.fixed,e.allowed,load_correct r u e⟩
  exact (not_lt_of_ge n) (lt_of_lt_of_le w.progress (Unroll.count_le _))

end

omit [Fintype V] in
theorem scan_time (r : Axis V) (t : Policy) (n : ℕ) (x : State V K) (es : List (Entry V K)) :
    (scan r t n x es).time ≤ 480*(n+1)*(r.len+1) := by
  induction n generalizing x es with
  | zero => simp only [scan,bind_time,ref_time,Pulse.join]; omega
  | succ n ih =>
    rw [scan,bind_time,bind_time,cases_time]
    have t := find_time r t x
    split
    · simp only [minus,Pulse.join]; nlinarith
    next v _ =>
      have p := takeStep_time r x v
      have i := ih (takeStep r x v).val.1 ((takeStep r x v).val.2::es)
      simp only [bind_time,minus,fst,snd,Pulse.cons,ref_time]
      nlinarith

theorem scan_spec (r : Axis V) (n : ℕ) (es : List (Entry V K)) (u : Valid t x a b)
    (e : Fintype.card V ≤ n+Unroll.count x.toStripe) :
    ∃ y p q ds, (scan r t n x es).val = (y,ds++es) ∧ Walk t y p q ds x a b := by
  induction n generalizing x a b es with
  | zero => exact ⟨x,a,b,[],rfl,.nil u (full_stop r u (by omega))⟩
  | succ n ih =>
    simp only [scan,bind_val,cases_val]
    have p := find_spec r t x u.fixed
    cases m : (find r t x).val with
    | none =>
      rw [m] at p
      exact ⟨x,a,b,[],rfl,.nil u p⟩
    | some v =>
      rcases v with ⟨h,l,f,B,c⟩
      rw [m] at p
      change Pick t x h l f B c at p
      let z := (load r x h (l,f,B,c)).val
      have w : Opened t x a b h l z := ⟨u,p.fixed,p.allowed,load_correct r u p⟩
      obtain ⟨a',b',v,i,j⟩ := w.next
      obtain ⟨y,p,q,ds,s,m⟩ := ih (write x h l z::es) v (by have := w.progress; omega)
      refine ⟨y,p,q,ds++[write x h l z],?_,.snoc m w i j⟩
      simpa only [takeStep_val,Pulse.fst,Pulse.snd,Pulse.cons,List.append_assoc,
        List.cons_append,List.nil_append] using s

end
end FastLDMI.Tier.Traverse
