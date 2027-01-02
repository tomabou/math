import NR15.Tier.SwClip
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

theorem clip (h : Kept chk r o α π p σ T A₀) (f : FitsInside α A₀ J)
    (c : respects root α) (a : ∀ i, σ i % 2 = 1) (e : m ≤ α.nodes) :
    Clip chk r o α.zone root π σ J m := by
  induction h generalizing m with
  | @void o π p σ =>
    exact ⟨_,p,_,_,.void,rfl,Nat.eq_zero_of_le_zero e |>.symm,c,f⟩
  | pair q b g =>
    exact ⟨_,_,_,_,.pair q b g,rfl,Nat.eq_zero_of_le_zero e |>.symm,c,f⟩
  | @merge o α β π p σ T U A B x y d l u =>
    obtain ⟨w,z⟩ := f.join x.clean.built.confined y.clean.built.confined d
    rw [Structure.nodes] at e
    exact Clip.merge (l w c.1 a (min_le_right _ _))
      (u z c.2 a (by omega)) d a
  | @raise o α π p σ T A₀ l j v h A child pos held allow legal off cross small range all entry u =>
    rw [Structure.nodes] at e
    rcases Nat.eq_or_lt_of_le e with t|t
    · exact ⟨_,_,_,_,.raise child pos held allow legal off cross small range all entry,rfl,t.symm,c,f⟩
    exact u (f.down child.clean.built cross) c a (Nat.le_of_lt_succ t)
  | adjust _ r g u => exact (u f c r e).adjust r (fun i m => ⟨(g i m).1,(g i m).2.2⟩)

theorem change_local {q : Fin n → Y} (m : LocalMap q M) (K : Matrix (Fin n) (Fin n) F) :
    Uncut.change (onChildren q K) M = onChildren q (Uncut.change K M) := by
  ext i j
  rw [show onChildren q (Uncut.change K M) i j = if q i = q j then Uncut.change K M i j else 0 from rfl]
  simp only [Uncut.change,Matrix.of_apply]
  simp only [Matrix.mulVec,dotProduct,mul_sum]
  have z : (0:F) = ∑ _ : Fin n, (0:F) := by simp
  conv => rhs;arg 3;rw [z]
  rw [← sum_ite_irrel]
  apply sum_congr rfl
  intro a _
  conv => rhs;arg 3;rw [z]
  rw [← sum_ite_irrel]
  apply sum_congr rfl
  intro b _
  by_cases x : M (axis F i) a = 0
  · simp [x]
  by_cases y : M (axis F j) b = 0
  · simp [y]
  have v : q a = q i := m i a x
  have w : q b = q j := m j b y
  simp only [onChildren,Matrix.of_apply,v,w];split <;> simp

end NR15.Radius
