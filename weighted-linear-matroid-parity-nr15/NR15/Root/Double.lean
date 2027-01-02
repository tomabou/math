import NR15.Root.Measure

/-! Compiled threshold doubling. A failed test certifies a lower
bound for every admissible split. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Chain
open NR53 NR15.Run Finset RangeCheck Many
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Sides Bank}

  {x : Surface F} {δ : I → Finset I}

abbrev Cursor (F : Type) := TrialInput F × Layers.Pick
def again (z : Cursor F) := !z.2.1
def update (z : Cursor F) (y : Choice) : Cursor F :=
  (((z.1.1.1,2*z.1.1.2),y.1),if y.2.1 then y.2 else Layers.none)
def seek : Row (Cursor F) (Cursor F) := fun z y t =>
  again z = true ∧ 1 ≤ t ∧ ∃ w, Attempt z.1 w t ∧ y = update z w
def cursor (x : Surface F) (a : ℕ) (d : Sides Bank) : Cursor F :=
  (((x,a),d),Layers.none)

theorem pay_seek : Bill F (Stopped (seek (F:=F)) again) := by
  apply Bill.stop _ (by circuit) (fun h => ⟨h.1,h.2.1⟩)
  apply Bill.uniform
  intro I a b T h
  choose w p u using fun i => (h i).2.2
  have d : Budget T := fun i => (h i).2.1
  have t := Paid.input (F:=F) (a:=a) (T:=T)
  have v := t.fst.seq (pay_attempt.paid p)
  exact ((t.pair v).thenFixed
    (show Fixed F (fun z : Cursor F × Choice => update z.1 z.2) by circuit) d).congr
      (fun i => (u i).symm)

def Rising (L : I → H) (K : Matrix I I F) (x : Surface F) (χ : I → Bool) (a : ℕ) :=
  base x ≤ a ∧ ∀ S, Proper L K S → a ≤ 2*mass (weight x χ) S

structure Splits (K : Matrix I I F) (L : I → H) (δ : I → Finset I)
    (χ : I → Bool) (x : Surface F) : Prop where
  skew : ∀ i j, K i j = -K j i
  symm : Layers.Symmetric δ
  ratio : (weights x).2 ≤ base x
  split : ∃ S, Proper L K S
  lower : ∀ S, Proper L K S → base x ≤ mass (weight x χ) S

theorem Splits.start (g : Splits K L δ χ x) :
    Rising L K x χ (base x) := ⟨le_rfl,fun S h => (g.lower S h).trans (by omega)⟩

theorem Covers.progress (g : Splits K L δ χ x) (h : Covers K L χ x a)
    (y : Rising L K x χ a) :
    a < volume x χ ∧ Rising L K x χ (2*a) := by
  obtain ⟨S,u⟩ := g.split
  exact ⟨(h _ u).trans_le (mono (subset_univ _)),
    y.1.trans (by omega),fun _ p => Nat.mul_le_mul_left _ (h _ p).le⟩

end NR15.Root.DNS.Chain
