import NR15.Tier.FoldParent
/-! On a black by white entry a whole interval is a single
row operation or a single column operation, chosen by pivot grade. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

theorem Related (p : Level.Sound n x) (h : Physical x C) (m : Near x d i j) :
    ∃ Y, trace x C d i j = shade x Y i j ∧ trace x C d j i = shade x Y j i := by
  cases d with
  | zero =>
    obtain ⟨Y,y⟩ := h.root
    exact ⟨Y,congrArg (fun M => M i j) y,congrArg (fun M => M j i) y⟩
  | succ d => exact h.lower _ _ _ (back p m)

theorem reverse (p : Level.Sound n x) (h : Physical x C) (m : Near x d i j) :
    trace x C d i j = -trace x C d j i := by
  obtain ⟨Y,l,r⟩ := Related p h m
  rw [l,r,shade_neg]

theorem masked (p : Level.Sound n x) (h : Physical x C) (m : Near x d i j)
    (e : ink x i ↔ ink x j) : trace x C d i j = 0 := by
  obtain ⟨Y,l,r⟩ := Related p h m
  rw [l,shade,Matrix.of_apply]
  split_ifs <;> tauto

theorem near_body (u : i ∈ Body p q) (v : j ∈ Body p q) :
    Near x (top q) i j :=
  (near_iff p).mpr ⟨_,in_body.mp u,in_body.mp v⟩

def action (p : Level.Sound n x) (q : Slot x) (e : ℕ) (D : Fin n → Fin n → F) (i j : Fin n) :=
  if ink x (hub p q) then D i j + flow x i.val (top q) e * D (hub p q) j
  else D i j + D i (hub p q) * flow x j.val (top q) e

theorem action_trace (p : Level.Sound n x) (h : Physical x C) (g : Sums n x)
    (e : ink x i) (f : ¬ink x j) (a : top q ≤ d) (b : d ≤ bot q)
    (m : i ∈ Level.cell x d (hub p q)) (w : j ∈ Level.cell x d (hub p q))
    (l : d < Level.depth x i.val) (u : d < Level.depth x j.val) :
    action p q (d+1) (trace x C (top q)) i j = trace x C (d+1) i j := by
  have y := near_body (home p q) (in_limit a b m)
  have z := near_body (home p q) (in_limit a b w)
  unfold action
  rw [after p h g q a b m w l u]
  split
  · rename_i k
    rw [masked p h y (iff_of_true k e),mul_zero,sub_zero]
  rename_i k
  rw [masked p h z (iff_of_false k f),mul_zero,add_zero,reverse p h y]
  ring

theorem action_eq {D E : Fin n → Fin n → F} (q : Slot x) (e : ℕ)
    (u : i ∈ Body p q) (v : j ∈ Body p q)
    (a : ink x i) (b : ¬ink x j)
    (l : ∀ i j, i ∈ Body p q → j ∈ Body p q → ink x i → ¬ink x j → D i j = E i j) :
    action p q e D i j = action p q e E i j := by
  unfold action
  split
  · rw [l i j u v a b,l _ j (home p q) v (by assumption) b]
  rw [l i j u v a b,l i _ u (home p q) a (by assumption)]

end Wave
end NR15.Tier.Fold
