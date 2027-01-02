import NR15.Flag.WeaveSave
/-! The saved vector at a label is defined independently of the
probe that will later read it. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Weave
open NR53 NR15.Run NR15.Flag.Numerical NR15.Flag.Ordered Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Aux.Crossing NR15.Flag.Ordered.Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {d : Mem (Event F)} {X : Mem Bundle.Packet} {z w : Mem ℕ}

variable {V : Type} [Zero V]
    {Y : ℕ → Mem V} {φ : V → F}
    {G : Mem F}

def Last (X : Mem Bundle.Packet) (c : Bool) (t i j : ℕ) :=
  (i=t ∧ j ∈ support (X t) c) ∨ i<t ∧ j ∈ closed X c i

def archive (X : Mem Bundle.Packet) (c : Bool) (Y : ℕ → Mem V) (t j : ℕ) :=
  if h : ∃ i, Last X c t i j then Y h.choose j else 0

namespace Track
variable (a : Track d c n X z w)
include a

theorem archived (u : t ≤ n) (m : Last X c t i j) :
    archive X c Y t j = Y i j := by
  have b : j ∈ saved X c t := by
    rcases m with ⟨_,h⟩|⟨q,h⟩
    · exact saved_at le_rfl h
    exact saved_at q.le h.1
  have h : ∃ k, Last X c t k j := ⟨_,m⟩
  rw [archive,dite_eq_left h,(a.final_at u b).unique h.choose_spec m]

theorem retains (u : t ≤ n) :
    sees (↑(saved X c t)) (φ ∘ archive X c Y t) G ↔
      sees (support (X t) c) (φ ∘ Y t) G ∧
      stale X c (fun i => φ ∘ Y i) 0 t G := by
  constructor
  · intro p
    constructor
    · intro j m
      rw [p j (saved_at le_rfl m),Function.comp_apply,a.archived u (.inl ⟨rfl,m⟩)]
      rfl
    intro i _ h j m
    rw [p j (saved_at h.le m.1),Function.comp_apply,a.archived u (.inr ⟨h,m⟩)]
    rfl
  rintro ⟨b,e⟩ j m
  obtain ⟨i,w,_⟩ := a.final_at u m
  rw [Function.comp_apply,a.archived u w]
  rcases w with ⟨rfl,q⟩|⟨l,q⟩
  · exact b _ q
  exact e _ (Nat.zero_le _) l _ q

theorem closed_value (u : t ≤ n) (e : t ≤ k) (l : k ≤ n)
    (p : j ∈ saved X c t) (q : j ∉ support (X t) c) :
    archive X c Y k j = archive X c Y t j := by
  obtain ⟨i,w,_⟩ := a.final_at u p
  rw [a.archived u w]
  rcases w with ⟨_,b⟩|⟨r,h⟩
  · exact (q b).elim
  exact a.archived l (.inr ⟨r.trans_le e,h⟩)

end Track
end NR15.Flag.Aux.Weave

