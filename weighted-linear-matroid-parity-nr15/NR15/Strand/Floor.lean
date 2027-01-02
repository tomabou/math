import NR15.Strand.Common

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Strand

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Wedge NR15.Ridge Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n t d k H : ℕ} {root a : Fin n → Fin n}
  {h : Fin n → Pile F} {i j l m : Fin n} {L : Set (Fin n)}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {u : Fin n → Fin n → F} {p : Fin n → ℤ} {χ : Fin n → Bool}
  {c c' : Deck F n} {f : Set (Fin n) → ℕ} {P : Mouth.Scale}

variable {X : Type} {src : Meter.Source F n} {goal : Target F X n} {a₀ : Bank.Old F n}
  {b₀ : Bank.New F n} [NeZero n]

theorem floor (v : Peak.Fit src goal K a₀ b₀) (g : Enough src.scale)
    (e : Descent.finished src a₀) (f₀ : Rated src.scale f) (i : Fin n) :
    Meter.value f (deck n b₀.state) i ≤ Meter.value f (Meter.system a₀) i := by
  obtain ⟨M,N,q⟩ := v.matchable
  unfold Peak.Match at q
  have u := nest q.old
  have w := nest q.new
  by_cases z : ∃ j ∈ Slope.cell a₀ i, j ∈ src.hit
  · obtain ⟨j,y,k⟩ := z
    have h : Mouth.mass src.scale (Slope.cell a₀ i) ≤ src.scale.2.2 := by
      by_cases l : (a₀.pile (a₀.owner i)).1 = 0
      · have d := (q.old.valid (a₀.owner i)).head.mp l
        apply small g
        apply binary (i:=a₀.owner i) q.binary
        have s := q.old.trees _ (q.old.fixed i)
        cases s with
        | leaf _ z => exact fun j a => ((z j).mp a).symm
        | node t _ _ pt => exact ((Nat.ne_of_gt (pt.exists_at _ t)) d).elim
      have r : a₀.owner j = a₀.owner i := y
      exact le_of_not_gt fun m => e j ⟨k,by rw [r]; exact Nat.pos_of_ne_zero l,by
        unfold Slope.weight Slope.cell Slope.bundle
        rw [r]
        exact m⟩
    have m : Meter.value f (deck n b₀.state) i = 0 := by
      apply sum_eq_zero
      intro d hd
      have l : zone (deck n b₀.state) d i ⊆ Slope.cell a₀ i := by
        intro j m
        exact q.groups _ _ ((Leaflet.aligned q.new).agree m.1 (mem_range.mp hd).le m.2)
      rw [Meter.bill,f₀.light _ ((Mouth.monotone l).trans h),Nat.mul_zero]
    rw [m]
    exact Nat.zero_le _
  refine compare u w q.binary g f₀ ?_
  have y : Reach.count src (Slope.cell a₀ i) = 0 := by
    apply Finset.card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro j b
    obtain ⟨a,d⟩ := mem_filter.mp b
    exact z ⟨j,d,Set.mem_toFinset.mp a⟩
  intro j b
  have z := q.distance (le_refl (0 : ℤ)) (x:=i) (j:=a₀.owner i) rfl (by
    intro l m k r
    have d := v.back _ _ r
    rw [Peak.credit_eq src (show a₀.owner l = a₀.owner i from m),Peak.credit,y] at d
    simpa using d) b.symm
  have := (abs_le.mp z).1
  omega


end NR15.Strand
