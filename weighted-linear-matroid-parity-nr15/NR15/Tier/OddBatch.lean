import NR15.Tier.Addresses

/-!
For each greedy label, the compact principal query is a line. Reading
its coordinates through the address map recovers the actual odd
response up to one nonzero scalar per word.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder.Layout.Numbering
open scoped Classical
open NR53 Matrix Ordinary Sum NR15.Tier.Stream Compare
variable {F W : Type} [Field F] {y : Layout F} {S : Fin y.n → Labels y.x}
  {u : Mem Bool} (h : Numbering y S u) (i : Fin y.n)
  {K : Matrix (B y.x) W F} {f : B y.x ⊕ W → F} {leg : Y y.x → B y.x ⊕ W}
  (p : Represents y.x K f leg (locY y.x))

include p in
theorem axis_inj : Function.Injective (h.axis i) := by
  rintro (r|j) (s|k) e
  · exact congrArg inl (row_inj (congrArg Fin.val e))
  · have q : rowCode r = rows y.x + y.encode (code (S i) k) := congrArg Fin.val e
    have z : rowCode r < rows y.x := row_lt _
    omega
  · have q : rows y.x + y.encode (code (S i) j) = rowCode s := congrArg Fin.val e
    have z : rowCode s < rows y.x := row_lt _
    omega
  · have q : y.encode (code (S i) j) = y.encode (code (S i) k) :=
      Nat.add_left_cancel (congrArg Fin.val e)
    have z := (h.address i j).2.1.symm.trans
      ((congrArg y.decode q).trans (h.address i k).2.1)
    exact congrArg inr (col_inj (restrict_represents p (S i)) z)

include p in
theorem real_entry (r : Rows (B y.x)) (j : Parts (S i)) :
    value y.x (rowCode r) (code (S i) j) =
      data (table (white y.x) K f)
        (tag (oldSet (S i)) (white y.x = true) (leg ∘ indexLeg (S i))) r j := by
  have e := table_spec (restrict_represents p (S i)) id r j
  have a : rowCode r < rows y.x := row_lt _
  have b := col_lt (restrict_represents p (S i)) id j
  simpa only [code,build,rectangle_in _ a b] using e

include p in
theorem local_matrix :
    y.batch.A.submatrix (h.axis i) (h.axis i) = localForm K f leg (S i) := by
  have at_axis (j k : Local (S i)) :
      y.batch.A (h.axis i j) (h.axis i k) =
        y.top (h.axis i j).val (h.axis i k).val -
        y.top (h.axis i k).val (h.axis i j).val :=
    rectangle_in (fun a b => y.top a b - y.top b a) (h.axis i j).isLt (h.axis i k).isLt
  have rl (r : Rows (B y.x)) : rowCode r < rows y.x := row_lt _
  have tt (j : Parts (S i)) : ¬ rows y.x + y.encode (code (S i) j) < rows y.x :=
    not_lt.mpr (Nat.le_add_right _ _)
  ext j k
  rw [Matrix.submatrix_apply,at_axis]
  rcases j with r|j <;> rcases k with s|k <;>
    simp only [axis,top,rl,tt,ite_true,ite_false,Nat.add_sub_cancel_left,
      (h.address i _).2.1,sub_zero,zero_sub,real_entry i p] <;> rfl

include p in
theorem kernel :
    OnKernel (nullspace (localForm K f leg (S i))) (padded y.batch.A (y.batch.set i.val))
      (gather F (h.axis i)) (lookup F (h.axis i)) := by
  have g := principal_kernel y.batch.A (h.axis_inj i p)
  rw [h.local_matrix i p,h.axis_range i] at g
  exact g

variable [Fintype W] [DecidableEq W]
  {key : Labels y.x → ℤ} (greed : ∀ i, S i ∈ greedy F (family K f leg) key)

include greed in
omit [Fintype W] [DecidableEq W] in
theorem live : lineVec K f leg (S i) ≠ 0 := by
  intro e
  apply greed i
  rw [family,e,map_zero]
  exact Submodule.zero_mem _

include h p greed in
theorem valid (n : 0 < y.n) : y.batch.Valid := by
  refine ⟨n,y.qpos,Nat.succ_pos _,y.alt,?_,fun _ a _ b => y.variation a b⟩
  intro j hj
  let k : Fin y.n := ⟨j,hj⟩
  exact ⟨_,(h.kernel k p).line ((lineVec_response (S k)).line (live k greed))⟩

include h greed in
theorem duration (price : Exterior.Price key) :
    y.batch.span ≤ y.q + allowance y.n y.d (depth y.x) := by
  obtain ⟨E,a,l⟩ := family_travel K f leg key price (ids (even y.x).pairs u)
  have e := h.words.length_le a greed l
  rw [h.card] at e
  exact Nat.add_le_add_left e _

variable [DecidableEq F]

def readLocal := lookup F (h.axis i) (fun r => y.batch.output r.val i.val)

include p greed in
theorem recover (n : 0 < y.n) :
    ∃ t : F, t ≠ 0 ∧ h.readLocal i = t • lineVec K f leg (S i) := by
  have c := (h.valid p greed n).correct i.val i.isLt
  have l := (h.kernel i p).symm.line c
  obtain ⟨t,e⟩ := ((lineVec_response _).line (live i greed)).gen _ l.kill
  exact ⟨t,fun z => l.ne (by rw [e,z,zero_smul]),e⟩

end NR15.Tier.Builder.Layout.Numbering
