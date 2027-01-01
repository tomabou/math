import FastLDMI.Tier.Traverse.Sizes

/-! # Linear search with cardinality and cumulative depth tests -/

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

variable [DecidableEq K]

def inspectAt (t : Policy) (x : State V K) (b : V → ℕ) (i : V) :
    Pulse (Option (Candidate V K)) := do
  let y ← peek x.toStripe i
  Pulse.cases y (fun _ => ref none) fun v => do
    let h ← fst v
    let u ← snd v
    let l ← fst u
    let d ← ref x.depth
    let m ← authorize t d b h l
    test m (fun _ => ref y) (fun _ => ref none)

def find (r : Axis V) (t : Policy) (x : State V K) := do
  let g ← ref x.m
  let b ← totals r g
  roll r.indices (inspectAt t x b) none prefer

omit [DecidableEq V] [Fintype V] in
theorem inspectAt_time (t : Policy) (x : State V K) (b : V → ℕ) (i : V) :
    (inspectAt t x b i).time ≤ 120 := by
  have k := (peek_spec x.toStripe i).1
  rw [inspectAt,bind_time,cases_time]
  split
  · simp only [ref_time]
    omega
  next v _ =>
    have j := authorize_time t x.depth b v.1 v.2.1
    simp only [bind_time,ref_time,ref_val,fst,snd,test_time]
    split <;> omega

omit [Fintype V] in
theorem find_time (r : Axis V) (t : Policy) (x : State V K) :
    (find r t x).time ≤ 16+r.len*160 := by
  simp only [find,bind_time,ref_time,ref_val]
  have k : ∀ a b : Option (Candidate V K), (prefer a b).time ≤ 4 :=
    fun a _ => by cases a <;> exact le_rfl
  have p := totals_time r x.m
  have v := roll_le r.indices none prefer (inspectAt_time t x (totals r x.m).val) k
  change _ ≤ 3+r.len*130 at v
  omega

def Passed (t : Policy) (x : State V K) (z : Candidate V K) :=
  Pick t x z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

theorem inspectAt_spec (r : Axis V) (t : Policy) (x : State V K)
    (i : V) (u : x.m (x.m i) = x.m i) :
    match (inspectAt t x (totals r x.m).val i).val with
    | none => ∀ l f B c, ¬Pick t x (x.m i) l f B c
    | some z => Passed t x z := by
  simp only [inspectAt,bind_val,(peek_spec x.toStripe i).2]
  cases k : x.nodes (x.m i) with
  | fork l f B c =>
    simp only [cases_val,bind_val,fst,snd,ref_val,test_val]
    by_cases g : (authorize t x.depth (totals r x.m).val (x.m i) l).val
    · rw [if_pos g]; exact ⟨u,k,(authorize_val r t x _ _).mp g⟩
    · rw [if_neg g]
      intro p q w z m
      obtain ⟨rfl,rfl,rfl,rfl⟩ := Twig.fork.inj (k.symm.trans m.tag)
      exact g ((authorize_val r t x _ _).mpr m.allowed)
  | point | pair =>
    intro l f B c m
    have j := m.tag
    rw [k] at j
    contradiction

theorem find_spec (r : Axis V) (t : Policy) (x : State V K)
    (u : ∀ i, x.m (x.m i) = x.m i) :
    match (find r t x).val with
    | none => Stop t x
    | some z => Passed t x z := by
  rw [find,bind_val,bind_val,ref_val,roll_val]
  let g := inspectAt t x (totals r x.m).val
  suffices ∀ b : List V, match b.foldr (fun i a => (prefer (g i).val a).val) none with
      | none => ∀ i ∈ b, ∀ l f B c, ¬Pick t x (x.m i) l f B c
      | some z => Passed t x z by
    have m := this r.indices
    split at m <;> rename_i e <;> rw [e]
    · intro i l f B c z
      have p := m i (r.contains i) l f B c
      rw [z.fixed] at p
      exact p z
    exact m
  intro b
  induction b with
  | nil => simp
  | cons i b ih =>
    rw [List.foldr_cons]
    have m := inspectAt_spec r t x i (u i)
    change match (g i).val with
      | none => ∀ l f B c, ¬Pick t x (x.m i) l f B c
      | some z => Passed t x z at m
    cases w : (g i).val with
    | some z => rw [w] at m; exact m
    | none =>
      rw [w] at m
      split at ih <;> rename_i e <;> rw [e]
      · intro j v
        rcases List.mem_cons.mp v with rfl|w
        · exact m
        exact ih j w
      exact ih

end
end FastLDMI.Tier.Traverse
