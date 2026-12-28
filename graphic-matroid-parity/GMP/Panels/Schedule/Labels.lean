import GMP.Panels.Schedule.Registration
import GMP.Near.Fixed.Formula

/-!
# Reading the frozen sheet into a pair of independent arrays

Each cell is produced by an expression over the retained office.
Every scalar evaluation is paid for, including inside both loops.
-/

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}


open GMP.Near.Fixed

variable {W Z : Type} {f : Office W × ℕ → Z} (d₀ : Z) (u : Formula Bit f)

/-- Run the supplied scalar expression once per metadata record, using
an independent cell in the result for each row of the chart. -/
def develop (x : Office W) : Run (Array Z) :=
  Cost.bind (Cost.size (ledger x.1)) fun n =>
    Shell.fill d₀ n fun i => u.run (x,i)

theorem develop_checked :
    Checked Bit (fun x => Reduction.ArrayCode.keep x (develop d₀ u x)) := by
  unfold develop
  apply letKeep
  · unfold ledger
    certify_cost
  have read : Shell.Reads Bit (fun z : Office W × ℕ => fun i => u.run (z.1,i)) :=
    .input (.pair (.fst (.fst .arg)) (.snd .arg)) u.check
  have full := Shell.checkedFill (E := Office W × ℕ) (n := Prod.snd) (d := fun _ => d₀)
    (.snd .arg) (.lit u.check.scalar d₀) read
  exact Checked.output full (Move.split (.fst (X := Office W)) .arg)

theorem develop_spec : ∃ b, ∀ x : Office W,
    let q := develop d₀ u x
    q.1.size = (ledger x.1).size ∧
      (∀ i < (ledger x.1).size, q.1[i]? = some (f (x,i))) ∧
      q.2 ≤ 5+(ledger x.1).size*(b+7) := by
  obtain ⟨b,cost⟩ := u.bounded
  refine ⟨b,fun x => ?_⟩
  obtain ⟨sz,contents,fee⟩ := Shell.fill_spec (n := (ledger x.1).size)
    (g := fun i => u.run (x,i)) (c := b) d₀ (fun _ _ => cost _)
  simp only [develop,Cost.bind,Cost.size]
  exact ⟨sz,fun i hi => (contents i hi).trans (congrArg some (u.value _)),by omega⟩

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}


open GMP.Near.Fixed

variable {W X Z : Type} {f : Office W × ℕ → X} {g : Office W × ℕ → Z}
  (d₁ : X) (d₂ : Z) (u : Formula Bit f) (v : Formula Bit g)

/-- Row labels and the associated auxiliary records occupy distinct
arrays, so the two downstream services can take ownership separately. -/
def dual : Code (Office W) (Office W × Array X × Array Z) :=
  ⟨fun x => Reduction.ArrayCode.keep x
    (Kernel.two (develop d₁ u) (develop d₂ v) x),
    Kernel.two_checked (develop_checked d₁ u) (develop_checked d₂ v)⟩

theorem dual_spec : ∃ b, ∀ x : Office W,
    let q := (dual d₁ d₂ u v).run x
    q.1.1 = x ∧ q.1.2.1.size = (ledger x.1).size ∧
      (∀ i < (ledger x.1).size, q.1.2.1[i]? = some (f (x,i))) ∧
      q.1.2.2.size = (ledger x.1).size ∧
      (∀ i < (ledger x.1).size, q.1.2.2[i]? = some (g (x,i))) ∧
      q.2 ≤ 12+(ledger x.1).size*b := by
  obtain ⟨l,left⟩ := develop_spec d₁ u
  obtain ⟨r,right⟩ := develop_spec d₂ v
  refine ⟨l+7+(r+7),fun x => ?_⟩
  obtain ⟨sl,rl,cl⟩ := left x
  obtain ⟨sr,rr,cr⟩ := right x
  refine ⟨rfl,sl,rl,sr,rr,?_⟩
  change (develop d₁ u x).2 + ((develop d₂ v x).2+0+1)+1 ≤ _
  rw [Nat.mul_add]
  omega

end GMP.Panels.Shelf
