import FastLDMI.Tier.Trial.Slots

/-! # Packing the selected physical and mandatory auxiliary coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
open Material
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V}
  {C D : Fin m → Prop} {E T : Finset (Fin n)} {w u a : Fin n} {i : Fin m}
  {R S : Grid (Fin m) (Fin n) K} {G G' : Sq K (m+n)}
  {L B : Sq K m} {v : Batch.Frame V K} {P : Packet (Fin m) K}

variable {L₀ : Finset V} {A : Polar.Change (Fin m) K}
  {E₀ : Finset (Fin (k+k))} {G₀ G₁ : Square K m k}
  {i₀ j₀ : Fin k}

def marks (D : Finset (Fin m)) (E : Finset (Fin n)) : Flags (m+n) :=
  fun j => decide (finSumFinEquiv.symm j ∈ D.disjSum E)

@[simp] theorem mem_marks (D : Finset (Fin m)) (E : Finset (Fin n)) (j : Fin (m+n)) :
    j ∈ Schur.mask (marks D E) ↔ finSumFinEquiv.symm j ∈ D.disjSum E := by
  simp [marks]

theorem marks_card (D : Finset (Fin m)) (E : Finset (Fin n)) :
    (Schur.mask (marks D E)).card = D.card + E.card := by
  have h : Schur.mask (marks D E) = (D.disjSum E).map finSumFinEquiv.toEmbedding := by
    ext j
    rw [mem_marks,mem_map]
    constructor
    · exact fun u => ⟨_,u,Equiv.apply_symm_apply _ _⟩
    rintro ⟨i,t,rfl⟩
    simpa using t
  rw [h,card_map,card_disjSum]

def combine (l : Fin m → Pulse Bool) (r : Fin n → Pulse Bool)
    (a : Fin (m+n)) : Pulse Bool := do
  let x ← splitIndex a
  Pulse.view x l r

theorem combine_time {l : Fin m → Pulse Bool} {r : Fin n → Pulse Bool}
    (a : ∀ i, (l i).time ≤ j) (b : ∀ i, (r i).time ≤ j) (x : Fin (m+n)) :
    (combine l r x).time ≤ 16+j := by
  have h := splitIndex_time x
  simp only [combine,bind_time,Pulse.view]
  cases (splitIndex x).val with
  | inl i => simp only [Sum.elim_inl]; have := a i; omega
  | inr i => simp only [Sum.elim_inr]; have := b i; omega

theorem combine_val {D : Finset (Fin m)} {l : Fin m → Pulse Bool} {r : Fin n → Pulse Bool}
    (a : ∀ i, (l i).val ↔ i ∈ D) (b : ∀ i, (r i).val ↔ i ∈ E) (x : Fin (m+n)) :
    (combine l r x).val = marks D E x := by
  rw [combine,bind_val,splitIndex_val,marks]
  cases finSumFinEquiv.symm x with
  | inl i =>
    change (l i).val = _
    apply Bool.eq_iff_iff.mpr
    simp [a]
  | inr i =>
    change (r i).val = _
    apply Bool.eq_iff_iff.mpr
    simp [b]

def atSlot (s : Traverse.Entry V K) := do
  let f ← ref s.frame
  Pulse.cases f (fun _ => ref false) fun _ => ref true

def globalBit (F : Jobs V K k) (a : Fin (k+k)) : Pulse Bool := do
  let i ← owner a
  let s ← Pulse.read F i
  atSlot s

def localBit (F : Jobs V K k) (i : Fin k) (a : Fin (k+k)) : Pulse Bool := do
  let j ← owner a
  let s ← Pulse.read F j
  let t ← Pulse.read F i
  let p ← ref s.item
  let q ← ref t.item
  let h ← ref p.hub
  let z ← ref q.scope
  let c ← atSlot s
  let d ← bit z h
  let e ← lt j.val i.val
  let f ← Batch.both c d
  Batch.both e f

section
omit [DecidableEq V] [Fintype V] [Field K]

theorem atSlot_val (s : Traverse.Entry V K) : (atSlot s).val = s.frame.isSome := by
  rw [atSlot,bind_val,ref_val]
  cases s.frame <;> rfl

theorem atSlot_time (s : Traverse.Entry V K) : (atSlot s).time = 6 := by
  rw [atSlot,bind_time,ref_val]
  cases s.frame <;> rfl

theorem globalBit_val (F : Jobs V K k) (a : Fin (k+k)) :
    (globalBit F a).val ↔ a ∈ mandatory F k := by
  simp only [globalBit,bind_val,owner_val,Pulse.read,atSlot_val,mandatory_slot]

theorem globalBit_time (F : Jobs V K k) (a : Fin (k+k)) : (globalBit F a).time ≤ 32 := by
  simp only [globalBit,bind_time,Pulse.read,atSlot_time]
  have := owner_time a
  omega

end

theorem both_time (a b : Bool) : (Batch.both a b).time = 3 := by cases a <;> rfl
theorem both_val (a b : Bool) : (Batch.both a b).val = (a && b) := by cases a <;> rfl

section
omit [Fintype V] [Field K]

theorem localBit_val (F : Jobs V K k) (i : Fin k) (a : Fin (k+k)) :
    (localBit F i a).val ↔ a ∈ descendants F i := by
  simp [localBit,Pulse.read,owner_val,atSlot_val,bit,Pulse.lt,both_val,descendant_slot,
    and_comm]

theorem localBit_time (F : Jobs V K k) (i : Fin k) (a : Fin (k+k)) :
    (localBit F i a).time ≤ 64 := by
  simp only [localBit,bind_time,Pulse.read,ref_time,atSlot_time,bit,Pulse.lt,both_time]
  have := owner_time a
  omega

end

end
end FastLDMI.Tier.Trial
