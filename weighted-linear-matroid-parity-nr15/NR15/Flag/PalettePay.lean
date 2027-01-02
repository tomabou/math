import NR15.Flag.PaletteJoin

/-! Linear cost of the two colored permutations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Palette
open NR53 NR15.Run Finset NR15.Root.DNS Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {X : Type}
  {x y : Ids} {S V : Finset ℕ} {a b : Mem Bool} {p q : ℕ}


variable {r : ι → Input}
    (t : Budget T) (l : ∀ i, ((r i).1.1.1:ℝ) ≤ T i)
    (n : ∀ i, ((r i).1.2.1:ℝ) ≤ T i)

include t l n

theorem paid_byColor (u : Bool) : Paid F r (fun i => byColor (r i) u) T := by
  have q : Fixed F (fun _ : Input × ℕ => u) := by cases u <;> circuit
  have v : Fixed F (fun z : Input × ℕ => mask z.1.2.1 u z.2) := by circuit
  have w : Fixed F (fun z : Input × ℕ => mask z.1.2.2 u z.2) := by circuit
  have a₀ := Stack.paid_take r Fixed.var.fst.fst v t l
  have b₀ := Stack.paid_take r Fixed.var.fst.snd w t n
  exact (a₀.pair b₀).seq (pay_scatter Fixed.var.fst.fst
    (Fixed.var.fst.fst.snd.get Fixed.var.snd) (Fixed.var.fst.snd.snd.get Fixed.var.snd)
    (Fixed.num 0).empty t (fun i => (Nat.cast_le.mpr (Stack.take_len ..)).trans (l i)))

abbrev Job := Input × Mem ℕ × Mem ℕ

def choice (g : Job) (p : ℕ) :=
  let i := g.1.1.1.2 p
  if g.1.2.1 i then g.2.1 i else g.2.2 i

theorem paid_merge : Paid F r (merge ∘ r) T := by
  let v : ι → Job := fun i => (r i,byColor (r i) true,byColor (r i) false)
  have p : Paid F r v T := Paid.input.pair
    ((paid_byColor t l n true).pair (paid_byColor t l n false))
  have e (i : ι) (j : ℕ) : choice (v i) j =
      join (r i).1.1 (r i).1.2 (r i).2.1 (r i).2.2 ((r i).1.1.2 j) := by
    unfold choice join v
    cases h : (r i).2.1 ((r i).1.1.2 j) <;> simp [h,byColor]
  refine (p.seq (pay_scatter Fixed.var.fst.fst.fst.fst
    (Fixed.var.fst.fst.fst.fst.snd.get Fixed.var.snd)
    (show Fixed F (fun z : Job × ℕ => choice z.1 z.2) by circuit) (Fixed.num 0).empty t l)).congr ?_
  intro i
  exact congrArg (fun f => scatter _ (r i).1.1.2 f (fun _ => 0)) (funext (e i))

end NR15.Flag.Ordered.Palette

