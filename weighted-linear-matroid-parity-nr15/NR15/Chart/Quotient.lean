import NR15.Chart.Mark
import NR15.Trace.Compress

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

open CrossInverse Neat Phys
variable {Y : Mat F (r+h+h) (p+h)} {H : Form F p}
  {k e : ℕ} {L : Prices (r+h+h) e}
  {B : Matrix (Fin (r+h+h)) (Fin (r+h+h)) F}
  {f : Fin (r+k) → Fin (r+h)} {g : Fin k → Fin h}

/-- Relations among the original columns modulo the private columns.
The basis is kept fixed during an internal odd query. -/
abbrev aux (Y : Mat F (r+h+h) (p+h)) :=
  space Y (Extra.encode (∅ : Selection p) univ)

def up (h : ℕ) (i : Axis p) : Axis (p+h) := (Fin.castAdd h i.1,i.2)

def inside (Y : Mat F (r+h+h) (p+h)) (z : Axis p → F) :=
  ∑ i : Axis p, z i • Y.col (up h i)

def Quotient (Y : Mat F (r+h+h) (p+h)) (J : Selection p) (H : Form F p) :=
  ∀ x, inside Y (coeff J x (H *ᵥ x)) ∈ aux Y

theorem Quotient.sweep (u : Quotient Y J H) (q : Sweep Y L B f g) :
    Quotient (swept Y L B f g) J H := by
  intro x
  rw [aux,← q.image]
  refine ⟨_,u x,?_⟩
  rw [inside,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,up,up,Sweep.col,glue_left]
  rfl

theorem col_sum {I J : Type} [Fintype J] (A : Matrix I J F) (z : J → F) :
    ∑ j, z j • A.col j = A *ᵥ z := by
  ext i
  rw [Finset.sum_apply,mulVec,dotProduct]
  apply sum_congr rfl
  exact fun j _ => mul_comm _ _

theorem Represents.quotient (u : Represents A J H) : Quotient (h:=0) A J H := by
  intro x
  change (∑ i, coeff J x (H *ᵥ x) i • A.col i) ∈ _
  rw [col_sum,u x]
  exact Submodule.zero_mem _

theorem mem_aux (Y : Mat F (r+h+h) (p+h)) (e : Fin h) (b : Bool) :
    Y.col (Fin.natAdd p e,b) ∈ aux Y :=
  (space_extra.mp (le_refl (aux Y))).2 e (mem_univ e) (Submodule.subset_span ⟨b,rfl⟩)

section
variable [DecidableEq F] {t : NR53.Bundle F} {A : Mat F t.r t.p} {J : Selection t.p}
    {H : Form F t.p} {w : Fin t.p → ℤ}

theorem Quotient.clean (u : Quotient t.a J H) (s : Sheet A w J t.a t.d) :
    Quotient t.sweep.a J H := by
  obtain ⟨f,g,q,b,c⟩ := t.labels s.neat (s.neat.located s.weak)
  change Quotient t.collect.a J H
  rw [t.matrix_spec q b c]
  exact u.sweep q

theorem Quotient.step (u : Quotient t.a J H) (s : Compact A w J t.a t.d) (pos : 0 < t.r) :
    Quotient (t.put t.step).a J H := by
  by_cases wide : 5*t.r < 2*t.h
  · rw [show t.step = t.moved.sweep.slot by simp [NR53.Bundle.step,wide]]
    exact Quotient.clean (t:=t.moved) u (t.moved_sheet s pos wide)
  rw [show t.step = t.slot by simp [NR53.Bundle.step,wide]]
  exact u

theorem Quotient.trail (u : Quotient t.a J H) (s : Compact A w J t.a t.d) (pos : 0 < t.r)
    (n : ℕ) : Quotient (t.atTime n).a J H := by
  induction n with
  | zero => exact u
  | succ n ih => exact Quotient.step (t:=t.atTime n) ih (t.trail_spec s pos n).2.2.1 pos

theorem Quotient.trim (u : Quotient t.a J H) (s : Compact A w J t.a t.d) (pos : 0 < t.r) :
    Quotient t.trim.a J H := by
  unfold NR53.Bundle.trim
  exact Quotient.trail (t:=t) u s pos t.rounds

theorem Quotient.pack (u : Quotient t.a J H) (s : Sheet A w J t.a t.d) (pos : 0 < t.r) :
    Quotient t.compress.a J H := by
  unfold NR53.Bundle.compress
  obtain ⟨_,c⟩ := t.sweep_spec s
  exact Quotient.trim (t:=t.sweep) (A:=A) (w:=w) (J:=J) (Quotient.clean (t:=t) u s) c pos

end

end NR15.Chart
