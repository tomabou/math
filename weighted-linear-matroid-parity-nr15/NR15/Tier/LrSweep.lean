import NR15.Tier.LrStride
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair Matrix Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d u v N H Q : ℕ}
  {i j : Fin n} {Y : Type} {κ : Replace.Packet F} {m : Mem Bool} {μ : Fin n → Prop}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ} {α : ι → Y}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool} {y : ι → Schedule}
  {n₀ d₀ a₀ b₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {m₀ : ι → Bool}
  {w : ι → Mem ℤ} {X : ι → Grid F} {s : ι → Ids}


theorem pay_sweep (d : 0 < δ)
    (g : ∀ i, Prepared (n₀ i) (a₀ i) (b₀ i) (N₀ i) (h₀ i) (Q₀ i) (f i) (y i))
    (m₀ : ι → Bool) (X : ι → Grid F) :
    Paid F (fun i => ((n₀ i,
        wrap (f i) (y i) (times (f i) (y i)) (h₀ i) (a₀ i) (b₀ i) (m₀ i)), X i))
      (fun i => sweep (n₀ i) (a₀ i) (b₀ i) (h₀ i) (f i) (y i) (times (f i) (y i)) (m₀ i) (X i))
      (fun i => price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let T := fun i => price δ (N₀ i) (h₀ i) (Q₀ i)
  let z := fun i => ((n₀ i,
    wrap (f i) (y i) (times (f i) (y i)) (h₀ i) (a₀ i) (b₀ i) (m₀ i)), X i)
  have p : Budget T := fun i => ((g i).budget d.le).budget
  have s : Fixed F (fun i : ℕ => decide (0 < i)) := by wireStep
  have e := Paid.input (F:=F) (a:=z) (T:=T)
  apply Paid.split (p:=fun i => decide (0 < a₀ i)) p
    (e.fst.snd.snd.fst.snd.thenFixed s p)
  · let A := {i : ι // decide (0 < a₀ i) = true}
    have w := pay_stages d (fun i : A => g i.val)
      (fun i => of_decide_eq_true i.property) (fun i => m₀ i.val) (fun i => X i.val)
    refine w.congr ?_
    intro i
    rw [sweep,ite_eq_left i.property]
  refine Paid.input.snd.congr ?_
  intro i
  rw [sweep,ite_eq_right i.property]

theorem RoutePermit.left (p : RoutePermit n d N H Q κ m) :
    Prepared n d n N H Q κ (plan n κ m) := by
  obtain ⟨i,μ,h⟩ := p
  letI : NeZero n := i
  exact ⟨i,d,μ,m,h,h.labels,Profile.left h.rows⟩

theorem RoutePermit.right (p : RoutePermit n d N H Q κ m) :
    Prepared n n d N H Q κ (plan n κ m) := by
  obtain ⟨i,μ,h⟩ := p
  letI : NeZero n := i
  exact ⟨i,d,μ,m,h,h.labels,Profile.right h.rows⟩

end NR15.Spur

