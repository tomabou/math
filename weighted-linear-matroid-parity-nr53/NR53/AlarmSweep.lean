import NR53.AlarmLeaves

/-! Activating or deactivating a source walks the opposite axis once. Removing a whole column at deactivation avoids having to keep obsolete interval identifiers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
open Tournament
variable {z : Lane} {P Q : Targets} {K : Grid ℕ} {q : ℕ × ℕ}

def sweep (n d : ℕ) (z : Lane) (i w : ℕ) := scan z (fun j y => put n d y j i w)

def prefixKey (K : Grid ℕ) (i w k : ℕ) : Grid ℕ :=
  fun j => if j < k then store (K j) i w else K j

def column (K : Grid ℕ) (i w : ℕ) : Grid ℕ := fun j => store (K j) i w

theorem prefix_step :
    setKey (prefixKey K i w k) k i w = prefixKey K i w (k+1) := by
  funext j
  by_cases v : j = k
  · subst j;simp [setKey,prefixKey]
  rw [setKey,store_other _ _ v]
  unfold prefixKey
  split_ifs <;> first | rfl | omega

theorem Tracks.prefix (e : Tracks n d P K z) (a : i < n) :
    Tracks n d P (prefixKey K i w k) (sweep n d z i w k) := by
  induction k with
  | zero => rw [show prefixKey K i w 0 = K by funext j;simp [prefixKey]];exact e
  | succ k ih =>
    have v := ih.put (j:=k) (w:=w) a
    rw [prefix_step] at v
    exact v

theorem Tracks.sweep (e : Tracks n d P K z) (a : i < n) :
    Tracks n d P (column K i w) (Alarm.sweep n d z i w (2^d)) := by
  have v := e.prefix (k:=2^d) (w:=w) a
  exact ⟨fun j l => by simpa [prefixKey,column,l] using v.trees _ l,v.globalTree⟩

end NR53.Alarm
