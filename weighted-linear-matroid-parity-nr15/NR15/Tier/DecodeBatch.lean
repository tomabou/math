import NR15.Tier.DecodeCost
/-! Dependent reconstruction only needs an upper bound per output,
not a table indexed by all physical labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Decode
open NR53 Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck NR15.Run
open NR15.Root.Flag (Sequence)
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {p h n m k : ℕ} {J : Selection p} {K : Selection (p+h)}
  {M : Mem Stack} {a : Stack} {e : I → ℕ} {o : I → I}
  {d : I → Selection m} {X : Finset I} {w : Sequence I F} {y : OA.Output}
  {t : ℝ}

open SignedTerminal (Output)
variable {o₀ : Output} {T : Set (Selection p)} {V : Set (Selection (p+h))}

abbrev Job := ℕ × Mem Stack × OA.Output
def one (x : (Job × ℕ) × Output) : Trial :=
  ((x.1.1.1,x.2),x.1.1.2.1,row x.1.1.2.2 x.1.2)
def PassAll : Row Job Output :=
  Pass (fun x => x.2.2.1) (fun _ => blank)
    (fun x y t => 1 ≤ t ∧ TrialCost (one x) y t)

theorem pay_decode : Bill F PassAll :=
  pay_pass (by circuit) (by circuit)
    (pay_once pay_trial one (by unfold one; circuit) id)

theorem cost (u : 1 ≤ t) (g : (y.1:ℝ)*(3*k+1:ℝ) ≤ t)
    (b : ∀ j < y.1, (row y j).1 ≤ 2*k ∧ (flatten M (row y j)).1 ≤ k) :
    PassAll (p,M,y) (decodeAll p M y) t := by
  let c := (3*k+1:ℝ)
  have o : 1 ≤ c := le_add_of_nonneg_left (by positivity)
  refine ⟨u,build p M y,fun _ => c,rfl,rfl,?_,by simpa [c,mul_add] using g⟩
  intro j h
  refine ⟨o,o,o,?_,rfl⟩
  have w := b j h
  change ((row y j).1:ℝ) + (flatten M (row y j)).1 ≤ 3*k+1
  exact_mod_cast (by omega : (row y j).1 + (flatten M (row y j)).1 ≤ 3*k+1)

theorem Lists.correct {a : SignedTerminal.Test F} {D : Set a.options}
    (g : Lists a.x.pairs D o₀) (u : Admissible a D) :
    a.Correct o₀ := by
  refine u.correct (fun i => g.size _ i.isLt) ?_ ?_
  · intro i j e
    exact Fin.ext (g.inj _ i.isLt _ j.isLt e)
  ext J
  rw [g.mem]
  exact ⟨fun ⟨i,m⟩ => ⟨i,i.isLt,m⟩,fun ⟨i,h,m⟩ => ⟨⟨i,h⟩,m⟩⟩

variable {v : Fin m → ℤ} {Q : Type} [Fintype Q] [DecidableEq Q]
  {raw : Selection m → Q → F}

theorem physical (g : Function.Injective e) (z : OA.Shows e o w y)
    (d₀ : ∀ i, Stack.Lists (M (e i)) ((d i).image Fin.val))
    (u : Published v raw d w id) (b : ∀ i, d (o i) = ∅)
    (j : Fin w.length) :
    Stack.Lists (flatten M (row y j.val)) ((labels d w j).image Fin.val) ∧
      (row y j.val).1 ≤ 2 * #(labels d w j) := by
  have l := z.rows j j.isLt
  refine ⟨flatten_arms g l d₀ (u.dis j) b,?_⟩
  rw [row,l.2]
  exact card_image_le.trans ((card_le_card (filter_subset _ _)).trans (u.short j))

end NR15.Tier.Study.Decode
