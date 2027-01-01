import FastLDMI.Blocking.Notes

/-!
A reference from one column to an incident edge is needed only if the
other column is live. Each reference can use the two saved pivots to test
for an extension, without searching for further independent rows.
-/

namespace FastLDMI.Blocking.Forest
open Root Sparse Finset

abbrev Refs (X I W : Type) := X → List (Note X I W)

variable {X I W K : Type} [Field K] {A : I → Prop} {B : I → X → K}
    {C : Columns X I} {L : List (Branch X W)} {S : List (Note X I W)}
    {R : Refs X I W} {i j : I} {x : X} {e : Note X I W}

def Names (A : I → Prop) (B : I → X → K) (x : X) (e : Note X I W) :=
  x = e.1.1 ∧ live A B e.1.2 ∨ x = e.1.2 ∧ live A B e.1.1

structure References (A : I → Prop) (B : I → X → K) (S : List (Note X I W))
    (R : Refs X I W) : Prop where
  sub : ∀ x, (R x).Sublist S
  name : ∀ x e, e ∈ R x ↔ e ∈ S ∧ Names A B x e

theorem Indexed.has (h : Indexed A B C) (x : X) : (C x).2.head?.isSome ↔ live A B x := by
  cases e : (C x).2.head? with
  | none => simp [h.empty e]
  | some i => exact iff_of_true rfl ⟨i,h.first e⟩

variable [DecidableEq X]

def addRef (C : Columns X I) (e : Note X I W) (R : Refs X I W) :=
  let x := e.1.1
  let y := e.1.2
  let s := if (C y).2.head?.isSome then Function.update R x (e::R x) else R
  if x ≠ y ∧ (C x).2.head?.isSome then Function.update s y (e::R y) else s

def refs (C : Columns X I) (S : List (Note X I W)) := S.foldr (addRef C) (fun _ => [])

theorem addRef_yes (b : Indexed A B C) (r : Names A B x e) :
    addRef C e R x = e::R x := by
  have l := b.has e.1.1
  have t := b.has e.1.2
  simp only [addRef]
  unfold Names at r
  split_ifs <;> (try simp only [Function.update_apply]) <;> grind

theorem addRef_no (b : Indexed A B C) (r : ¬ Names A B x e) :
    addRef C e R x = R x := by
  have l := b.has e.1.1
  have t := b.has e.1.2
  simp only [addRef]
  unfold Names at r
  split_ifs <;> (try simp only [Function.update_apply]) <;> grind

theorem refs_spec (b : Indexed A B C) (S : List (Note X I W)) :
    References A B S (refs C S) := by
  induction S with
  | nil => constructor <;> simp [refs]
  | cons e S ih =>
    change References A B (e::S) (addRef C e (refs C S))
    constructor
    · intro x
      by_cases k : Names A B x e
      · rw [addRef_yes b k]; exact (ih.sub x).cons₂ _
      rw [addRef_no b k]; exact (ih.sub x).cons _
    intro x u
    by_cases k : Names A B x e
    · rw [addRef_yes b k,List.mem_cons,ih.name,List.mem_cons]
      grind
    rw [addRef_no b k,ih.name,List.mem_cons]
    grind

variable [DecidableEq K]

def winner (B : I → X → K) (i : I) (e : Note X I W) : Option I :=
  match e.2.2 with
  | none => none
  | some (r,q) => if sep B e.1.1 e.1.2 i r then some r else
    match q with
    | none => none
    | some u => if sep B e.1.1 e.1.2 i u then some u else none

def possible (B : I → X → K) (i : I) (e : Note X I W) := (winner B i e).isSome

omit [DecidableEq X] in
theorem winner_spec (h : winner B i e = some j) :
    picked e.2.2 j ∧ minor B i j e.1.1 e.1.2 ≠ 0 := by
  unfold winner at h
  cases r : e.2.2 with
  | none => simp [r] at h
  | some u =>
    rcases u with ⟨p,q⟩
    rw [r] at h
    simp only [] at h
    split at h
    · rename_i k; cases h
      exact ⟨by simp [picked],by simpa [sep] using k⟩
    cases q with
    | none => contradiction
    | some q =>
      simp only [] at h
      split at h
      · rename_i k; cases h
        exact ⟨by simp [picked],by simpa [sep] using k⟩
      contradiction

omit [DecidableEq X] in
theorem possible_iff (b : Basis A B e.1.1 e.1.2 e.2.2) (i : I) :
    possible B i e ↔ ∃ j, A j ∧ minor B i j e.1.1 e.1.2 ≠ 0 := by
  rw [b.rows]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp h
    exact ⟨j,winner_spec hj⟩
  rintro ⟨j,hj,k⟩
  unfold possible winner
  cases r : e.2.2 with
  | none => simp [picked,r] at hj
  | some u =>
    rcases u with ⟨p,_|q⟩
    · simp [picked,r] at hj
      subst j; simp [sep,k]
    simp [picked,r] at hj
    rcases hj with rfl|rfl
    · simp [sep,k]
    simp [sep,k]
    split <;> rfl

end FastLDMI.Blocking.Forest
