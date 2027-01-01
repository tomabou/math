import FastLDMI.Audit.CallTree.Basic

/-! # Both directions and exact command receipts for the primitive transitions -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


variable {ind : Bool} {c : Option ℕ} {d e : Fin m → ℕ}

theorem Align.exists (h : E.Align x y a) :
    ∃ l, Align E x y l ∧ tally l = a := by
  cases h with
  | go p =>
    rw [←norm_out] at p ⊢
    exact ⟨_,.go p,by rw [tally_append,alignPre_eq,tally_issue,norm_out]; rfl⟩

theorem Align.erase (h : Align E x y i) : E.Align x y (tally i) := by
  cases h with
  | go p =>
    rw [tally_append,alignPre_eq,tally_issue,norm_out]
    rw [norm_out] at p
    exact .go p

theorem Align.unique (det : Deterministic E.op) (h : Align E x y i) (g : Align E x v j) :
    y = v ∧ i = j := by
  cases h with
  | go p =>
    cases g with
    | go q =>
      obtain ⟨rfl,rfl⟩ := det p q
      exact ⟨rfl,rfl⟩

theorem Ask.exists (h : E.Ask P ind c x y d a) :
    ∃ l, Ask E P ind c x y d l ∧ tally l = a := by
  cases h with
  | go p =>
    rw [←askCommand_eq] at p
    exact ⟨_,.go p,by rw [tally_append,askPre_eq,tally_issue,askCommand_eq]; rfl⟩

theorem Ask.erase (h : Ask E P ind c x y d i) :
    E.Ask P ind c x y d (tally i) := by
  cases h with
  | go p =>
    rw [tally_append,askPre_eq,tally_issue,askCommand_eq]
    rw [askCommand_eq] at p
    exact .go p

theorem Ask.unique (det : Deterministic E.op) (h : Ask E P ind c x y d i)
    (g : Ask E P ind c x v e j) : y = v ∧ d = e ∧ i = j := by
  cases h with
  | go p =>
    cases g with
    | go q =>
      obtain ⟨rfl,rfl⟩ := det p q
      exact ⟨rfl,rfl,rfl⟩

theorem Up.exists (h : E.Up P ind d x y a) :
    ∃ l, Up E P ind d x y l ∧ tally l = a := by
  cases h with
  | go p =>
    rw [←upCommand_eq] at p
    rw [←move_out]
    exact ⟨_,.go p,by rw [tally_append,upPre_eq,tally_issue,upCommand_eq]; rfl⟩

theorem Up.erase (h : Up E P ind d x y i) : E.Up P ind d x y (tally i) := by
  cases h with
  | go p =>
    rw [tally_append,upPre_eq,tally_issue,upCommand_eq,move_out]
    rw [upCommand_eq] at p
    exact .go p

theorem Up.unique (det : Deterministic E.op) (h : Up E P ind d x y i) (g : Up E P ind d x v j) :
    y = v ∧ i = j := by
  cases h with
  | go p =>
    cases g with
    | go q =>
      obtain ⟨rfl,rfl⟩ := det p q
      exact ⟨rfl,rfl⟩

end FastLDMI.CallTree
