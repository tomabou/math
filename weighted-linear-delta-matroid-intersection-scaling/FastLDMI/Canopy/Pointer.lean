import FastLDMI.Canopy.Move
import FastLDMI.Numeric.Entry.Pullback

/-! # The current upper pointer of a physical pair coordinate -/
open Sum Finset LDMI
namespace FastLDMI.Harvest
open Numeric Numeric.Entry Unroll Arbor
variable {T I K W : Type} [DecidableEq T] [DecidableEq I] [DecidableEq W] {k : ℕ}
  (d : Slot W k) (s : Fin k → Event (Axes T I) K)

def nextPtr (a : Fin k) (r : I ⊕ I → Axes W I) (i : I ⊕ I) : Axes W I :=
  if inr i = (s a).hub then inl (d.key a) else r i

def ptr : ℕ → I ⊕ I → Axes W I
  | 0 => inr
  | n+1 => if h : n < k then nextPtr d s ⟨n,h⟩ (ptr n) else ptr n

def owner : Axes W I → Option (I ⊕ I)
  | inl h => (d.decode h).bind fun a => (s a).hub.getRight?
  | inr i => some i

def birth (h : W) := ((d.decode h).map Fin.val).getD k

@[simp] theorem birth_key (a : Fin k) : birth d (d.key a) = a.val := by
  simp [birth]

theorem ptr_succ (a : Fin k) (i : I ⊕ I) : ptr d s (a.val+1) i =
    if inr i = (s a).hub then inl (d.key a) else ptr d s a.val i := by
  rw [ptr,dif_pos a.isLt]
  rfl

@[simp] theorem own (n : ℕ) (i : I ⊕ I) : owner d s (ptr d s n i) = some i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases b : n < k
    · rw [ptr_succ d s ⟨n,b⟩]
      split
      next h => simp [owner,← h]
      exact ih
    rw [ptr,dif_neg b]; exact ih

theorem ptr_inj (n : ℕ) : Function.Injective (ptr d s n) := by
  intro i j h
  simpa only [own,Option.some.injEq] using congrArg (owner d s) h

theorem born {h : W} {i : I ⊕ I} {n : ℕ} (u : ptr d s n i = inl h) : birth d h < n := by
  induction n with
  | zero => cases u
  | succ n ih =>
    rw [ptr] at u
    split at u
    · rw [nextPtr] at u
      split at u
      · rw [← Sum.inl.inj u,birth_key]; exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt (ih u)
    exact Nat.lt_succ_of_lt (ih u)

variable [Field K]

def coeff (h : W) (x : Axes W I) : K :=
  match d.decode h, owner d s x with
  | some a, some i => if ptr d s a.val i = x then (s a).row (inr i) else 0
  | _, _ => 0

theorem coeff_key (a : Fin k) (i : I ⊕ I) :
    coeff d s (d.key a) (ptr d s a.val i) = (s a).row (inr i) := by
  simp [coeff]

theorem coeff_nz {h : W} {x : Axes W I} (u : coeff d s h x ≠ 0) :
    ∃ a i, d.key a = h ∧ ptr d s a.val i = x ∧ (s a).row (inr i) ≠ 0 := by
  unfold coeff at u
  split at u
  next a i l _ =>
    split at u
    next q => exact ⟨a,i,(d.lookup ..).mp l,q,u⟩
    exact (u rfl).elim
  exact (u rfl).elim

theorem tri : Cone.Triangular (coeff d s) := by
  refine ⟨birth d,fun h j u => ?_⟩
  obtain ⟨a,i,rfl,l,_⟩ := coeff_nz d s u
  rw [birth_key]; exact born d s l

end FastLDMI.Harvest
