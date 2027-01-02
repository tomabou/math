import NR15.Flag.WeaveKeep
/-! A caller supplies the saved rows at the selected cut.
The forward and backward programs exchange the two cut views. -/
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

variable {V : Type} [Zero V] {Y : ℕ → Mem V} {φ : V → F}
    {S : ℕ → Set ℕ} {R : ℕ → Claim F} {E : Claim F}

def seen (X : Mem Bundle.Packet) (c : Bool) (Y : ℕ → Mem V)
    (φ : V → F) (t : ℕ) := sees (↑(saved X c t)) (φ ∘ archive X c Y t)

def left (X : Mem Bundle.Packet) (c : Bool) (Y : ℕ → Mem V)
    (φ : V → F) (S : ℕ → Set ℕ) (o r : ℕ) (E : Claim F) : Claim F := fun G =>
  seen X c Y φ o G ∧ warm X c (fun i => φ ∘ Y i) S o r G ∧ E G

def right (X : Mem Bundle.Packet) (c : Bool) (Y : ℕ → Mem V)
    (φ : V → F) (r : ℕ) (E : Claim F) : Claim F := fun G =>
  seen X c Y φ r G ∧ E G

theorem endpoints (a : Track d c n X z w)
    (stages : ∀ i, o ≤ i → i < o+m → Local d X c (fun i => φ ∘ Y i) S R l back i)
    (env : ∀ i, o ≤ i → i < o+m → ∀ G, E G → R i G)
    (fixed : ∀ G H, hold (rangeOf S o (o+m)) G H → E G → E H)
    (stop : o+m ≤ n) :
    Pass d o m c l back (rangeOf S o (o+m)) (left X c Y φ S o (o+m) E) (right X c Y φ (o+m) E) := by
  have p : left X c Y φ S o (o+m) E = state X c (fun i => φ ∘ Y i) S 0 o (o+m) E := by
    funext G
    rw [left,seen,a.retains (show o ≤ n by omega),state]
    simp only [and_assoc]
  have q : right X c Y φ (o+m) E = state X c (fun i => φ ∘ Y i) S 0 (o+m) (o+m) E := by
    funext G
    have k : warm X c (fun i => φ ∘ Y i) S (o+m) (o+m) G :=
      fun _ h t => (t.not_ge h).elim
    rw [right,seen,a.retains stop,state]
    simp only [and_assoc,k,true_and]
  rw [p,q]
  exact run a stages env fixed (Nat.zero_le _) stop le_rfl

theorem domain (q : ∀ i, o ≤ i → i < o+m → S i ⊆ support (X (i+1)) c) :
    rangeOf S o (o+m) ⊆ ↑(saved X c (o+m)) := by
  rintro j ⟨i,h,u,g⟩
  exact saved_at u (q i h u g)

end NR15.Flag.Aux.Weave

