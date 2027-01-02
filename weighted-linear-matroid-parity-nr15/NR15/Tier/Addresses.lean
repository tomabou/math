import NR15.Tier.Numbering

/-! Original odd rows and the selected columns are precisely the
active principal coordinates of a layout. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum
variable {F : Type} [Field F] {x : Input F}

omit [Field F] in
theorem row_onto (x : Input F) {j : ℕ} (r : j < rows x) :
    ∃ i : Rows (B x), rowCode i = j := by
  unfold rows at r
  by_cases a : j < black x
  · exact ⟨inl (inl ⟨j,a⟩),rfl⟩
  by_cases b : j < 2*black x
  · exact ⟨inl (inr ⟨j-black x,by omega⟩),Nat.add_sub_of_le (not_lt.mp a)⟩
  exact ⟨inr (),show 2*black x = j by omega⟩

def code (T : Labels x) := colCode (U := oldSet T) (q := white x = true)
    x (locY x ∘ indexLeg T)

theorem code_eq {T : Labels x} (j : Parts T) :
    code T j = 2*((part T j).1.elim (limit x) Fin.val) + (part T j).2.toNat := by
  rcases j with (⟨i,b⟩|⟨_,b⟩|⟨j,b⟩)
  · rfl
  · rfl
  · change 2 * black x + (2*j.val.val+b.toNat) = 2*(black x+j.val.val) + b.toNat
    omega

namespace Layout.Numbering
variable {y : Layout F} {S : Fin y.n → Labels y.x} {u : Mem Bool} (h : Numbering y S u)
  (i : Fin y.n)

include h in
theorem address (j : Parts (S i)) :
    let k := y.encode (code (S i) j)
    k < 2*(y.d+1) ∧ y.decode k = code (S i) j ∧ y.keep i.val (k/2) = true := by
  have r : (Builder.part (S i) j).1 ∈ (trialPad y.x).lift (S i) :=
    ((part_names _).range _ (Builder.part (S i) j).2).mp ⟨j,rfl⟩
  obtain ⟨a,b,c⟩ := h.cols _ r
  let z := (Builder.part (S i) j).1.elim (limit y.x) Fin.val
  have e : code (S i) j/2 = z := by
    rw [code_eq]
    unfold z
    cases (Builder.part (S i) j).2 <;> simp <;> omega
  have g : y.encode (code (S i) j)/2 = y.pos z := by rw [encode,e]; omega
  dsimp only
  have f : y.pos z ≤ y.d := a
  refine ⟨by rw [encode,e]; omega,?_,by rw [g]; exact c⟩
  rw [decode,g,show y.orig (y.pos z) = z from b,encode,e]
  omega

include h in
theorem represented {k : ℕ} (r : k < 2*(y.d+1)) (a : y.keep i.val (k/2) = true) :
    ∃ j : Parts (S i), y.encode (code (S i) j) = k := by
  obtain ⟨j,p,e⟩ := h.to_pair (i := i) (by omega) a
  let c := decide (k%2 = 1)
  have u : c.toNat = k%2 := by
    by_cases l : k%2 = 1
    · simp [c,l]
    · simp [c,show k%2 = 0 by omega]
  obtain ⟨z,g⟩ := ((part_names _).range _ c).mpr p
  refine ⟨z,?_⟩
  rw [code_eq,g]
  dsimp only
  rw [e,u]
  exact h.from_code r

def axis : Local (S i) → Fin y.q
  | inl r => ⟨rowCode r,(row_lt r).trans_le y.rows_le⟩
  | inr j => ⟨rows y.x + y.encode (code (S i) j),
      Nat.add_lt_add_left (h.address i j).1 _⟩

theorem axis_mem (v : Local (S i)) : h.axis i v ∈ y.batch.set i.val := by
  rw [Compare.Batch.set,NR15.Tier.Stream.mem_ids]
  change y.maskData i.val (h.axis i v).val = true
  rw [y.mask_eq i.isLt (h.axis i v).isLt,active]
  cases v with
  | inl r => exact ite_eq_left (row_lt r)
  | inr j =>
    simp only [axis,not_lt.mpr (Nat.le_add_right _ _),ite_false,Nat.add_sub_cancel_left]
    exact (h.address i j).2.2

theorem axis_range :
    Set.range (h.axis i) = (y.batch.set i.val : Set (Fin y.q)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨j,rfl⟩
    exact h.axis_mem i j
  intro j hj
  have e : y.maskData i.val j.val = true := (NR15.Tier.Stream.mem_ids _ _).mp hj
  rw [y.mask_eq i.isLt j.isLt,active] at e
  by_cases a : j.val < rows y.x
  · obtain ⟨r,t⟩ := row_onto y.x a
    exact ⟨inl r,Fin.ext t⟩
  rw [ite_eq_right a] at e
  have w : j.val < rows y.x + 2*(y.d+1) := j.isLt
  obtain ⟨k,z⟩ := h.represented i (by omega) e
  exact ⟨inr k,Fin.ext (by simp only [axis,z]; omega)⟩

end Layout.Numbering
end NR15.Tier.Builder
