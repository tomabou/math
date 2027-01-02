import NR15.Tier.SrMarked
import NR15.Tier.UdFocus

/-! Modified postorder splicing. In contrast with the threshold scan in
`TieLabReviewSize`, this version calls the local solver only where the
price actually changed. The ticket for every other root is a copy. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}
variable [NeZero n]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable [NeZero m] {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}

def hot_act (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) (j l : ℕ)
    (w : Mem Bool) (v : Addresses) : Splice.Patch F :=
  if D.cool j then unchanged D j l
  else emit D.width w v (solver (problem D j l v))

def hot_item (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) (j : ℕ) : Splice.Patch F :=
  if D.accept j then hot_act solver D j (D.blocks j) (D.mark j) (D.ids j)
  else Splice.empty F D.width

def hot_output (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) :=
  Splice.loop D.width D.init (hot_item solver D) D.size

def hot_series (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) (k : ℕ) :=
  (hot_item solver D k).1

def hot_shift (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) :=
  Splice.coord (hot_series solver D) D.runs.1

theorem Focus.hot_large (f : Focus D book α J side j γ b (D.ids j) e)
    (h : D.cool j = true) :
    hot_item solver D j = Review.unchanged D j (D.blocks j) := by
  rw [hot_item,ite_eq_left f.accepted,hot_act,ite_eq_left h]


theorem Focus.hot_solve (f : Focus D book α J side j γ b (D.ids j) e)
    (h : D.cool j ≠ true) :
    hot_item solver D j =
      emit n (D.mark j) (D.ids j) (solver (problem D j (D.blocks j) (D.ids j))) := by
  rw [hot_item,ite_eq_left f.accepted,hot_act,ite_eq_right h,f.ready.width]


theorem Prepared.hot_item (t : Prepared D book α J side)
    (issuer : Issuer F) (g : HotSolves solver) (h : k < D.size) :
    Splice.Sound n (hot_series solver D k) := by
  unfold hot_series
  by_cases a : D.accept k = true
  · obtain ⟨_,_,e,f⟩ := t.focus h a
    let : NeZero (D.ids k).1.1 := ⟨f.nonempty.ne'⟩
    by_cases q : D.cool k = true
    · rw [f.hot_large q]
      exact f.kept
    rw [f.hot_solve q]
    exact (f.hot_trace issuer g).2.sound
  rw [Review.hot_item,ite_eq_right a,t.width]
  exact Splice.sound_vacant

/-! The address map used in the correctness proof is the prefix hot_length of the executed appends. -/
namespace Prepared
variable (t : Prepared D book α J side)

include t


theorem hot_strip :
    (hot_output solver D).1 = Splice.form n (hot_series solver D) D.size := by
  rw [hot_output,Splice.tape_eq,t.width]
  rfl


theorem hot_sound (issuer : Issuer F) (g : HotSolves solver) :
    Splice.Sound n (hot_output solver D).1 := by
  rw [t.hot_strip]
  exact Splice.sound (fun _ h => t.hot_item issuer g h)


theorem hot_maps : Monotone (hot_shift solver D) ∧ hot_shift solver D 0 = 0 ∧
    hot_shift solver D D.file.count = (hot_output solver D).1.1.1 := by
  have q := t.directory.indexed.partition
  rw [t.hot_strip]
  exact ⟨Splice.coord_monotone q,Splice.coord_zero q,Splice.coord_last q⟩


theorem hot_covers (h : j < D.size) :
    Splice.Covers (Review.hot_item solver D j).1.1 (hot_output solver D).1.1
      (Splice.offset (hot_series solver D) j) := by
  rw [t.hot_strip]
  exact Splice.covers n (hot_series solver D) h

end Prepared

/-! A component has a hot_single nonempty contribution. All of its interior blocks contribute zero output length. -/
namespace Focus
variable (f : Focus D book α J side j γ b v e)

include f


theorem hot_entry_offset :
    hot_shift solver D b = Splice.offset (hot_series solver D) j := by
  rw [← f.slots.first]
  exact Splice.coord_cut f.ready.directory.indexed.partition f.slots.left.le


theorem hot_cover : Splice.Covers (hot_item solver D j).1.1 (hot_output solver D).1.1 (hot_shift solver D b) := by
  rw [f.hot_entry_offset]
  exact f.ready.hot_covers f.slots.left


theorem hot_flat (h : j < k) (d : k ≤ j + D.blocks j) :
    Splice.offset (hot_series solver D) k =
      Splice.offset (hot_series solver D) j + (hot_item solver D j).1.1.1 := by
  induction k,h using Nat.le_induction with
  | base => exact Splice.offset_add _ _
  | succ k h ih =>
    have z : D.accept k ≠ true := f.slots.skipped f.ready.tagged f.root h d
    have b : (hot_series solver D k).1.1 = 0 := by
      rw [hot_series,hot_item,ite_eq_right z]
      rfl
    rw [Splice.offset_add,b,Nat.add_zero,ih (Nat.le_of_succ_le d)]


theorem hot_length : offsetSize (hot_shift solver D) b γ = (hot_item solver D j).1.1.1 := by
  rw [offsetSize,f.hot_entry_offset,← f.slots.last]
  have h : hot_shift solver D (cut D.runs.1 (j+D.blocks j)) =
      Splice.offset (hot_series solver D) (j+D.blocks j) :=
    Splice.coord_cut f.ready.directory.indexed.partition f.slots.room
  rw [h,f.hot_flat (Nat.lt_add_of_pos_right f.slots.pos) le_rfl,Nat.add_sub_cancel_left]

end Focus

/-! A write is possible only at an accepted, small component. Any two hot_writes of the same coordinate have the same block index. -/

theorem hot_writes {i : ℕ} (d : (hot_item solver D k).2.1 i = true) :
    D.accept k = true ∧ D.cool k ≠ true ∧ D.mark k i = true := by
  by_cases h : D.accept k = true
  · rw [hot_item,ite_eq_left h,hot_act] at d
    split at d
    next _ => exact (Bool.false_ne_true d).elim
    next t => exact ⟨h,t,d⟩
  rw [hot_item,ite_eq_right h] at d
  exact (Bool.false_ne_true d).elim


theorem Focus.hot_single (f : Focus D book α J side j γ b v e)
    (u : x ∈ γ.zone) (h : k < D.size)
    (w : (hot_item solver D k).2.1 x.val = true) : k = j := by
  obtain ⟨y,_,q⟩ := hot_writes w
  have d := (f.area x).mp u
  rw [Data.mark,f.ready.width,member_at] at q d
  exact f.ready.tagged.unique f.slots.left f.accepted h y (q.symm.trans d)


theorem Prepared.hot_written (t : Prepared D book α J side) (h : k < D.size)
    (w : (Review.hot_item solver D k).2.1 x.val = true) :
    ∃ γ b, Root α 0 γ b ∧ 0 < γ.nodes ∧ x ∈ γ.zone := by
  obtain ⟨a,_,d⟩ := hot_writes w
  obtain ⟨γ,b,_,g⟩ := t.focus h a
  exact ⟨γ,b,g.root,g.slots.nodes t.directory.indexed,(g.area _).mpr d⟩


theorem Prepared.hot_unwritten (t : Prepared D book α J side) (issuer : Issuer F) (g : HotSolves solver)
    (x : Fin n) (u : ∀ k < D.size, (Review.hot_item solver D k).2.1 x.val ≠ true) :
    (hot_output solver D).2.1 x.val = D.init x.val ∧ (hot_output solver D).2.2 x.val = (x.val,1,0) := by
  rw [hot_output,t.width]
  exact Splice.unused x.isLt (fun _ h => t.hot_item issuer g h) u

/-! Evaluate the output price and partner arrays on each root without assuming any order of the other roots. -/

theorem Focus.hot_read (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : HotSolves solver) (s : D.cool j ≠ true)
    (x : Fin n) (u : x ∈ γ.zone) :
    let y := solver (problem D j (D.blocks j) (D.ids j))
    (hot_output solver D).2.1 x.val = prices n (D.ids j) y x.val ∧
      (hot_output solver D).2.2 x.val = ops n (D.ids j) y x.val := by
  have q : (hot_item solver D j).2.1 x.val = true := by
    rw [f.hot_solve s]
    exact (f.area _).mp u
  have h := Splice.applied (r:=hot_item solver D) (fees:=D.init) (l:=D.size) x.isLt
    (fun _ b => f.ready.hot_item issuer g b) f.slots.left q
    (fun _ b v d => v.ne' (f.hot_single u b d))
  rw [f.hot_solve s] at h
  dsimp only
  rw [hot_output,f.ready.width]
  exact h


theorem Focus.hot_idle (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : HotSolves solver) (s : D.cool j = true)
    (x : Fin n) (u : x ∈ γ.zone) :
    (hot_output solver D).2.1 x.val = D.start n x ∧ D.old n x = D.start n x ∧
      (hot_output solver D).2.2 x.val = (x.val,1,0) := by
  have z := f.ready.hot_unwritten issuer g x (by
    intro k h v
    have d := (hot_writes v).2.1
    rw [f.hot_single u h v] at d
    exact d s)
  exact ⟨z.1,f.cold s _ u,z.2⟩


theorem Prepared.hot_free (t : Prepared D book α J side) (issuer : Issuer F) (g : HotSolves solver)
    (x : Fin n) (u : x ∉ α.zone) :
    (hot_output solver D).2.1 x.val = D.start n x ∧ (hot_output solver D).2.2 x.val = (x.val,1,0) := by
  apply t.hot_unwritten issuer g
  intro k h v
  obtain ⟨_,_,r,_,w⟩ := t.hot_written h v
  exact u (r.sub w)

/-! A nonempty root is copied exactly or replaced by the certified sparse repair. -/

theorem Focus.hot_rebuilt (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : HotSolves solver) (s : D.cool j ≠ true) :
    Resolved book solver D.file.tape J (D.old n) (Branched.signs side) (D.start n)
      (fun i => (hot_output solver D).2.1 i.val) (hot_output solver D).1.1
      (hot_output solver D).2.2 (hot_shift solver D) γ b := by
  obtain ⟨V,τ,q,t⟩ := f.task
  have h := (f.hot_execute issuer g q t).2
  have z := f.hot_cover (solver:=solver)
  have y := f.hot_length (solver:=solver)
  rw [f.hot_solve s] at z y
  refine ⟨V,m,inferInstance,e,τ,problem D j (D.blocks j) (D.ids j),q,f.full,f.count,f.input q t,?_,?_⟩
  · exact h.saved f.order z (fun i => f.hot_read issuer g s _ (active e f.full.size i))
  exact (h.length (n:=n) (v:=D.ids j) (w:=D.mark j)).symm.trans y.symm


theorem Focus.hot_ticket (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : HotSolves solver) :
    Ticket book solver D.file.tape J (D.old n) (Branched.signs side) (D.start n)
      (fun i => (hot_output solver D).2.1 i.val) (hot_output solver D).1.1
      (hot_output solver D).2.2 (hot_shift solver D) γ b := by
  rw [Ticket,ite_eq_right (f.slots.nodes f.ready.directory.indexed).ne']
  by_cases h : D.cool j = true
  · have z := f.hot_cover (solver:=solver)
    have y := f.hot_length (solver:=solver)
    rw [f.hot_large h] at z y
    exact Or.inl ⟨f.hot_idle issuer g h,z.copy f.copied.1,y.trans f.copied.2⟩
  exact Or.inr (f.hot_rebuilt issuer g h)

theorem Prepared.hot_partitioned (t : Prepared D book α J side)
    (issuer : Issuer F) (g : HotSolves solver) :
    Partitioned book solver D.file.tape J (D.old n) (Branched.signs side) (D.start n)
      (fun i => (hot_output solver D).2.1 i.val) (hot_output solver D).1.1
      (hot_output solver D).2.2 (hot_shift solver D) α 0 := by
  intro γ b u
  by_cases q : γ.nodes = 0
  · rw [Ticket,ite_eq_left q]
    intro x a
    apply t.hot_unwritten issuer g
    intro k h v
    obtain ⟨_,_,r,y,w⟩ := t.hot_written h v
    rw [← (u.unique_axis t.tagged.apart r a w).1,q] at y
    exact Nat.lt_irrefl _ y
  obtain ⟨j,e,f⟩ := t.at_root u (Nat.pos_of_ne_zero q)
  let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
  exact f.hot_ticket issuer g

theorem Focus.hot_amount (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : HotSolves solver) :
    (hot_series solver D j).1.1 ≤ 10*m ∧
      (hot_series solver D j).2.1.1 ≤ 6*D.height j := by
  have a := f.active_rows
  unfold hot_series Data.height
  by_cases h : D.cool j = true
  · rw [f.hot_large h]
    refine ⟨f.copied.2.trans_le f.limits.1,?_⟩
    change D.blocks j ≤ _
    have w := f.limits.2
    omega
  rw [f.hot_solve h]
  have v := (f.hot_trace issuer g).2
  refine ⟨v.length.trans_le v.count,?_⟩
  exact v.blocks.trans (by omega)


theorem Prepared.hot_sizes (t : Prepared D book α J side)
    (issuer : Issuer F) (g : HotSolves solver) (h : j < D.size) :
    (hot_series solver D j).1.1 ≤ (if D.accept j then 10*D.cols j else 0) ∧
      (hot_series solver D j).2.1.1 ≤ (if D.accept j then 6*D.height j else 0) := by
  by_cases u : D.accept j = true
  · obtain ⟨_,_,_,f⟩ := t.focus h u
    let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
    rw [ite_eq_left u,ite_eq_left u]
    exact f.hot_amount issuer g
  rw [hot_series,Review.hot_item,ite_eq_right u,ite_eq_right u,ite_eq_right u]
  exact ⟨le_rfl,le_rfl⟩

/-! Bound the total records and compressed pages in the assembled hot_output. -/

theorem Prepared.hot_bounds (t : Prepared D book α J side)
    (issuer : Issuer F) (g : HotSolves solver) :
    (hot_output solver D).1.1.1 ≤ 10*D.width ∧
      (hot_output solver D).1.2.1.1 ≤ 6*D.rows := by
  rw [t.hot_strip,(Splice.bounds ..).1,(Splice.bounds ..).2]
  have z {j : ℕ} := t.hot_sizes (j:=j) issuer g
  constructor
  · calc
      _ ≤ ∑ k ∈ range D.size, if D.accept k then 10*D.cols k else 0 :=
        sum_le_sum fun _ h => (z (mem_range.mp h)).1
      _ = 10*∑ k ∈ D.used, D.cols k := by rw [Data.used,← sum_filter,Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ t.widths
  calc
    _ ≤ ∑ k ∈ range D.size, if D.accept k then 6*D.height k else 0 :=
      sum_le_sum fun _ h => (z (mem_range.mp h)).2
    _ = 6*∑ k ∈ D.used, D.height k := by rw [Data.used,← sum_filter,Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ t.heights


end NR53.Repair.Actual.Forest.Review
