import NR15.Flag.WeaveSets
/-! A logical state consists of the active packet, the already
closed names, and the preloaded white fringe of the remaining
interval. The environment contains fixed readings such as pins. -/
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

def stale (X : Mem Bundle.Packet) (c : Bool) (Y : Grid F) (h t : ℕ) : Claim F :=
  fun G => ∀ i, h ≤ i → i < t → sees (closed X c i) (Y i) G

def warm (X : Mem Bundle.Packet) (c : Bool) (Y : Grid F) (S : ℕ → Set ℕ) (t r : ℕ) : Claim F :=
  fun G => ∀ i, t ≤ i → i < r → sees (support (X (i+1)) c \ S i) (Y (i+1)) G

def state (X : Mem Bundle.Packet) (c : Bool) (Y : Grid F) (S : ℕ → Set ℕ)
    (h t r : ℕ) (E : Claim F) : Claim F :=
  fun G => sees (support (X t) c) (Y t) G ∧ stale X c Y h t G ∧ warm X c Y S t r G ∧ E G

def body (X : Mem Bundle.Packet) (c : Bool) (Y : Grid F) (S : ℕ → Set ℕ)
    (h t r : ℕ) (E : Claim F) : Claim F :=
  fun G => stale X c Y h t G ∧ warm X c Y S (t+1) r G ∧ E G

def src (X : Mem Bundle.Packet) (c : Bool) (Y : Grid F) (S : ℕ → Set ℕ)
    (t : ℕ) (E : Claim F) :=
  carries (support (X t) c) (support (X (t+1)) c) (S t) (Y t) (Y (t+1)) E

def dst (X : Mem Bundle.Packet) (c : Bool) (Y : Grid F) (t : ℕ) (E : Claim F) :=
  stores (support (X t) c) (support (X (t+1)) c) (Y t) (Y (t+1)) E

variable {S : ℕ → Set ℕ} {R : ℕ → Claim F} {E : Claim F} {Y : Grid F}
    {G H : Mem F}

theorem before (k : t < r) (e : ∀ G, E G → R t G) :
    state X c Y S h t r E G ↔ src X c Y S t (R t) G ∧ body X c Y S h t r E G := by
  constructor
  · rintro ⟨a,b,w,g⟩
    exact ⟨⟨a,w t le_rfl k,e _ g⟩,b,fun _ l => w _ (by omega),g⟩
  rintro ⟨⟨a,u,_⟩,b,w,g⟩
  refine ⟨a,b,?_,g⟩
  intro i e f
  rcases e.eq_or_lt with rfl|e
  · exact u
  exact w _ e f

theorem after (k : h ≤ t) (e : ∀ G, E G → R t G) :
    state X c Y S h (t+1) r E G ↔ dst X c Y t (R t) G ∧ body X c Y S h t r E G := by
  constructor
  · rintro ⟨a,b,w,g⟩
    exact ⟨⟨a,b t k (by omega),e _ g⟩,fun _ l u => b _ l (by omega),w,g⟩
  rintro ⟨⟨a,u,_⟩,b,w,g⟩
  refine ⟨a,?_,w,g⟩
  intro i e f
  rcases (Nat.le_of_lt_succ f).eq_or_lt with rfl|f
  · exact u
  exact b _ e f

structure Local (d : Mem (Event F)) (X : Mem Bundle.Packet) (c : Bool) (Y : Grid F)
    (S : ℕ → Set ℕ) (R : ℕ → Claim F) (l : ℕ) (back : Bool) (t : ℕ) : Prop where
  changed : support (X t) c ∩ support (X (t+1)) c ⊆ S t
  inside : S t ⊆ support (X (t+1)) c
  pass : Pass d t 1 c l back (S t) (src X c Y S t (R t)) (dst X c Y t (R t))

end NR15.Flag.Aux.Weave

