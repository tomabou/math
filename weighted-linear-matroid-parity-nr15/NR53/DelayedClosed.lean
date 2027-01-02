import NR53.DelayedGood

/-! At the final cut, the scan computes exactly the entire response space and correctly decides every terminal linear query. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}
variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}
variable {P : I → Prop} {N : Table F H I} {G : Posted F I} {τ : I → ℕ}
  {B : Set I}

section

structure Closed (E : R.Resolution) (M : Table F H I) (L : Posted F I)
    (σ : I → ℕ) : Prop extends Frame E M L σ where
  all : ∀ i, R.permits M i → L.used i
  untouched : ∀ i, ¬(M (R.ofAxis i)).live → D.c i = 0 ∧
    ∀ j, L.used j → (D.B *ᵥ L.v j) i = 0

theorem Good.closed {u : Desk F H I} (b : Good E Set.univ P u) (h : u.Done R Set.univ) :
    Closed E u.M u.L u.order :=
  ⟨b.frame,fun i => h.1 i (Set.mem_univ i),fun i => (b.quiet h).free i (Set.mem_univ i)⟩

namespace Closed
variable [Fintype H] (s : Closed E M L σ)
include s

theorem final : Quiet R M L Set.univ := by
  refine s.toFrame.quiet (fun _ _ i d => False.elim (d (Set.mem_univ i)))
    (fun _ _ => s.all _) (fun _ _ _ => Set.mem_univ _) ?_
  rintro i _ c t y (⟨_,rfl⟩|⟨j,h,_,rfl⟩)
  · exact (s.untouched i c).1
  · exact (s.untouched i c).2 _ h

theorem exact_test (z : I → F) : R.Blocks univ D.c z ↔ L.Orth z :=
  ⟨fun h i a => (R.blocks_iff ..).mp h _ (s.space i a),
    s.final.test (fun _ _ => ⟨Set.mem_univ _,Set.mem_univ _⟩)⟩

theorem terminal (z : I → F) :
    (∃ T, R.success z T) ↔ ∃ i, L.used i ∧ z ⬝ᵥ L.v i ≠ 0 := by
  simpa [Blocks,Posted.Orth,inputRow,Family.inputRow] using not_congr (s.exact_test z)

end Closed

end

/-! Proof-only extension by zero across different time classes. Candidate and group data in memory are unchanged. This imports the normalization theorem without a physical row copy. -/
section

def shade (R : Hubs D H) (M : Table F H I) : Table F H I :=
  fun k => {M k with entry := fun i =>
    if (M k).live ∧ (M (R.ofAxis i)).time = (M k).time then (M k).entry i else 0}

theorem shade_eq (e : M k = M l) : shade R M k = shade R M l := by
  simp only [shade,e]

theorem shade_live : (shade R M k).live ↔ (M k).live := Iff.rfl

namespace Frame
variable (b : Frame E M L σ)
include b

omit b in
theorem at_entry (c : (M k).live) (e : M (R.ofAxis i) = M k) :
    (shade R M k).entry i = (M k).entry i :=
  ite_eq_left ⟨c,congrArg Cell.time e⟩

theorem shade_pin (c : (M k).live) :
    (shade R M k).entry (shade R M k).pin ≠ 0 :=
  (at_entry c (b.anchor k)).symm ▸ b.nonzero c

theorem shade_equal (e : (M k).time = (M l).time) :
    (shade R M k).entry = (shade R M l).entry := by
  funext i
  by_cases h : (M k).live
  · have a : (M l).live := by rwa [Cell.live,← e]
    have z := (b.parent _ h).issued
    rw [e] at z
    have t := b.notice_unique z (b.parent _ a).issued
    simp only [shade,h,a,t,e]
  · have a : ¬(M l).live := by rwa [Cell.live,← e]
    simp [shade,h,a]

theorem shade_gate (u : L.used i) :
    (shade R M (R.ofAxis i)).entry ⬝ᵥ L.v i = 0 := by
  rw [← b.gate u]
  apply sum_congr rfl
  intro j _
  by_cases a : L.v i j = 0
  · simp [a]
  rw [at_entry (b.permits _ u).1 (b.inner _ u _ a)]

end Frame

end

end Delayed

end NR53.Skew.Hubs
