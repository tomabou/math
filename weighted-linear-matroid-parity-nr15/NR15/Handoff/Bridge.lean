import NR15.Handoff.Covered

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Handoff

open NR53 Matrix Finset NR53.Wedge NR53.Phys NR53.Front NR53.Repair
open NR15.Ridge NR15.Volume NR15.Journal
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d t H N h J u l b k j₀ i₀ : ℕ}
 {i j a : Fin n} {S C U : Set (Fin n)} {g g' : Fin n → Fin n}
 {G K : Matrix (Fin n) (Fin n) F} {x y : Fin n → F} {γ : Fin n → Bool}
 {A B V W : Grid F} {p : Mouth.Scale} {z z' : Cabinet F} {f : Mem Bool} {r : Ids}
 {ι : Type*} {T : ι → ℝ} {δ : ℝ}

variable {χ : Fin n → Bool} {X : List (Fin n)} {κ : Spin.Archive F (Fin n)} {c : Deck F n}
  {σ : Fin n → ℤ} {L L' : List (Stroke F n)} {m₀ : Mem ℕ} {v : ℝ}

variable {Y : ℕ → Fin n → F} {Q b₀ : ℕ}
variable {s : Call F}


variable (q : Covered δ p χ b t H N h J Q G s U)
include q

theorem Covered.nle : n ≤ Q :=
  q.shape.wide.trans (le_trans (by rw [mul_add,mul_one];exact Nat.le_add_left ..) q.base)

theorem Covered.one : 1 ≤ bid δ N H (Q+k) := by
  have h₁ : ((1:ℕ):ℝ) ≤ bid δ N H (Q+k) :=
    bid_ge q.log q.shape.height (q.shape.pos.trans (q.nle.trans (Nat.le_add_right _ _)))
  norm_num at h₁
  exact h₁

theorem Covered.limit (m : Marked S f) :
    ∀ r, ((frame r (batch s b f A V)).2:ℝ) * (frame r (batch s b f A V)).1.1 ≤
      bid δ N H (Q + Mouth.mass p S) := by
  have z₀ := q.shape.fee m
  intro r
  rw [← Nat.cast_mul]
  refine bid_ge q.log q.shape.height ?_
  apply le_trans _ (Nat.le_add_left ..)
  cases r
  · change count s * (ids f b).1 ≤ Mouth.mass p S
    rw [q.exactSize]
    exact (Nat.le_add_right ..).trans z₀
  · change b * (ids f (count s)).1 ≤ Mouth.mass p S
    rw [q.exactSize]
    exact (Nat.le_add_left ..).trans z₀

theorem bridge (m : Marked (S \ C) f) (w : See b S g K A) (v₀ : Advance S C g g' G)
    (e : See b C g' (transport G K) V) :
    See b S g' (transport G K) (cross (batch s b f A V)) ∧
    Ready δ (batch s b f A V) (bid δ N H (Q + Mouth.mass p (S \ C))) := by
  have y₀ := q.shape.fee m
  obtain ⟨l,l'⟩ := q.grid (q.shape.many q.fits (amount f b))
    (rowview (ids f b) A) ((Nat.le_add_right ..).trans y₀)
  obtain ⟨r,r'⟩ := q.grid (q.shape.few q.fits (amount f n))
    (colview (ids f n) b A K) ((Nat.le_add_left ..).trans y₀)
  refine ⟨?_,q.one,?_,?_,q.limit m,?_⟩
  · change See b S g' (transport G K)
      (patch f (count s) b (applyTo (query false (batch s b f A V)))
        (applyTo (query true (batch s b f A V))) V)
    unfold query frame batch
    dsimp only
    rw [q.exactSize]
    exact v₀.patch w m e l r
  · change (count s:ℝ) ≤ _
    rw [q.exactSize]
    exact bid_ge q.log q.shape.height (q.nle.trans (Nat.le_add_right ..))
  · exact bid_ge q.log q.shape.height ((q.shape.black.trans q.nle).trans (Nat.le_add_right ..))
  intro o
  cases o <;> unfold query frame batch <;> dsimp only <;> rw [q.exactSize]
  · exact l'
  · exact r'


end NR15.Handoff
