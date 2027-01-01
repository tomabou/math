import FastLDMI.Summit.Watch

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Summit
open Polar Arbor Global Global.Marked Pulse
noncomputable section
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A : Mat (Axes T I) K} {y : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G H : Square T I K}
    {N M u R τ β fee n : ℕ} {kern : MM.Kernels} {v : Axis (Axes T I)}
    {t : Finset T} {d : Finset I}
    {ε b c : ℝ} {m i : ℕ} {data : Label m i}
variable [DecidableEq K]


open Stability

theorem pre_shift (M : ℕ) (j : ∀ i k, joint Z i k = joint X i k) :
    Global.Shift M X Z 0 := by
  apply Meter.Shift.top M le_rfl
  intro i _ k _
  rw [j,add_zero]

theorem pre_cap (j : ∀ i k, joint Z i k = joint X i k)
    (h : Bounded M R X) : Bounded M R Z := by
  have t : Meter.Shift univ X Z 0 := fun _ _ _ _ => by rw [j,add_zero]
  exact Meter.Cap.change (r:=0) h t

theorem pre_charge (M R τ : ℕ) (j : ∀ i k, joint Z i k = joint X i k) :
    charge M R τ Z ≤ charge M R τ X := by
  have h := Meter.credit_nonneg (M^2) R le_rfl (pre_shift M j)
  simp only [Meter.credit,mul_zero,add_zero,sub_nonneg] at h
  exact Nat.mul_le_mul_left _ (Int.toNat_le_toNat h)

theorem reflect (j : ∀ i k, joint Z i k = joint X i k)
    {s : Pulse (Marked.State T I K)} (a : Paid M R τ Z Q J s n) :
    Paid M R τ X Q J s n := by
  have u := Meter.Shift.trans (pre_shift M j) a.shift
  exact ⟨a.matrix,a.normal,u,a.elapsed.trans (Nat.add_le_add_right (pre_charge _ _ _ j) _)⟩

def price (β R M p : ℕ) := Hill.coeff β R * (M^3*(M+p))

theorem fixed_ok (p : Glen.Plan kern K v M β R) (h : Prepared M R F X L)
    (r : ∀ e, F.tight ∅ e → e = ∅) (z : F.Step t d A)
    {q : Marked.State T I K}
    (g : Reframe.Rebuilt (plant F) (plant (F.forward A t d 0)) (axes t d) X L q) :
    let F₁ := F.forward A t d 0
    let F₂ := F.forward A t d 4
    let s := Dell.run kern v M R (axes t d) mate (plant F₁).pay (plant F₂).pay q.1 q.2
    ∃ H J, Assembled (plant F) (plant F₁) (axes t d) X.toBed q.1 L H ∧
      RiseStep F₁ F₂ q.1 s.val.1 H J ∧
      Paid M R (Hill.boost β R) X F₂ J s (price β R M (axes t d).card) := by
  obtain ⟨H,o,e,n,j,w⟩ := g
  have f := (Distance.pivotAt z h.matched).forest h.forest.toSurface o
  have u := whole (lifted _ _ _ _) (fun i => (Crossing.axes_stable F t d i).symm)
    z.newAlt f n (pre_cap j h.bound)
    (.inl (w ⟨invol,Crossing.separate_before h.nonneg r z.chosen⟩))
  have a := Crossing.paid z h.matched h.forest o
  have l := Hill.switch p (by decide : 0 ≤ 4) f z.newAlt a z h.nonneg r
  have b {Y N} (k : Dell.Converted M (axes t d) (plant (F.forward A t d 0)) (plant (F.forward A t d 4))
      q.1 Y H N) : Hill.Billed M (axes t d) Y := by
    apply Hill.switch p le_rfl k.repair.new z.newAlt _ z h.nonneg r
    exact fun i hi => (k.single (inl i) rfl).trans (a i hi)
  obtain ⟨J,c,t,w⟩ := Hill.finish p u e l b
  exact ⟨H,J,o,⟨c.repair,c.roots,c.single⟩,reflect j ⟨t,c.normal,c.shift,w⟩⟩


end
end FastLDMI.Summit
