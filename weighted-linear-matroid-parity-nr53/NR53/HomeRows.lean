import NR53.AddressPrice
import NR53.HIEntry
import NR53.Tape

/-! Place complete rows at pair or singleton addresses. The default
row is shared by all unused positions. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset Matrix
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F]
variable {a : Roster} {i : ℕ}

def lay {Y : Type} (zero : Y) (n : ℕ) (key : ℕ → ℕ) (v : ℕ → Y) : Mem Y :=
  scan (fun _ => zero) (fun i t => store t (key i) (v i)) n

theorem lay_at {Y : Type} (z : Y) (key : ℕ → ℕ) (v : ℕ → Y) {n i : ℕ}
    (hi : i < n) (un : ∀ j < n, key i = key j → i = j) :
    lay z n key v (key i) = v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change store (lay z n key v) (key n) (v n) (key i) = _
    by_cases e : i = n
    · subst i; exact store_same _ _ _
    rw [store_other _ _ (mt (un n (by omega)) e)]
    exact ih (by omega) (fun j h => un j (by omega))

theorem lay_miss {Y : Type} (z : Y) (key : ℕ → ℕ) (v : ℕ → Y) {n k : ℕ}
    (un : ∀ j < n, k ≠ key j) : lay z n key v k = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change store (lay z n key v) (key n) (v n) k = _
    rw [store_other _ _ (un n (by omega))]
    exact ih (fun j h => un j (by omega))

theorem at_key (o : Order J S a) (i : LocalAxes J S) :
    basisId p a (o.basisOrder i).val = axisId (ids J S i) := by
  rw [o.basisId_eq]
  simp [old]

theorem key_unique (o : Order J S a) (i j : Fin r)
    (h : basisId p a i.val = basisId p a j.val) : i.val = j.val := by
  rw [o.basisId_eq,o.basisId_eq] at h
  exact congrArg Fin.val (old_inj o.basisOrder (axisId_inj h))

def flatRows (r p : ℕ) (b : Mem Bool) (C : Grid F) : Grid F :=
  rectangle r (2*p) (fun i j => if b (j/2) then 0 else C i j)

def fullGrid (r p : ℕ) (b : Mem Bool) (a : Roster) (C : Grid F) :=
  lay (fun _ => 0) r (basisId p a) (flatRows r p b C)

omit [DecidableEq F] in
theorem home (o : Order J S a) (b : Mem Bool) (C : Grid F) (i : LocalAxes J S) :
    fullGrid r p b a C (axisId (ids J S i)) =
      flatRows r p b C (o.basisOrder i).val := by
  rw [← at_key o i]
  exact lay_at _ _ _ (o.basisOrder i).isLt (fun j h => key_unique o _ ⟨j,h⟩)

omit [DecidableEq F] in
theorem away (o : Order J S a) (b : Mem Bool) (C : Grid F) (k : Ground r p)
    (h : ¬keeps J S k) : fullGrid r p b a C (axisId k) = fun _ => 0 := by
  apply lay_miss
  intro j hj
  rw [o.basisId_eq ⟨j,hj⟩]
  exact fun e => h ((axisId_inj e).symm ▸ old_mem o.basisOrder ⟨j,hj⟩)

omit [DecidableEq F] in
theorem beyond (o : Order J S a) (b : Mem Bool) (C : Grid F) (k : ℕ)
    (h : 2*p+r ≤ k) : fullGrid r p b a C k = fun _ => 0 := by
  apply lay_miss
  intro j hj
  rw [o.basisId_eq ⟨j,hj⟩]
  rcases old o.basisOrder ⟨j,hj⟩ with ⟨l,d⟩|l
  · cases d <;> simp [axisId,leg] <;> omega
  · simp only [axisId];omega

end NR53.Ordinary.HI
