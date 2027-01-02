import NR53.TieLabReviewSave

/-! The executable control flow scans old blocks in postorder and invokes the solver once for each small top piece. -/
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

def unchanged (D : Data F) (j l : ℕ) : Splice.Patch F :=
  (Splice.publish (Relay.run (Relay.copy D.file D.runs j l D.width)),(Splice.empty F D.width).2)

def act (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) (j l : ℕ)
    (w : Mem Bool) (v : Addresses) : Splice.Patch F :=
  if D.cap < v.1.2 then unchanged D j l
  else emit D.width w v (solver (problem D j l v))

def item (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) (j : ℕ) : Splice.Patch F :=
  if D.accept j then act solver D j (D.blocks j) (D.mark j) (D.ids j)
  else Splice.empty F D.width

def output (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) :=
  Splice.loop D.width D.init (item solver D) D.size

def series (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) (k : ℕ) :=
  (item solver D k).1

def shift (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) :=
  Splice.coord (series solver D) D.runs.1

theorem Focus.accepted (f : Focus D book α J side j γ b v e) :
    D.accept j = true := f.slots.begun f.ready.tagged f.root

theorem Focus.large (f : Focus D book α J side j γ b (D.ids j) e)
    (h : D.cap < (D.ids j).1.2) :
    item solver D j = Review.unchanged D j (D.blocks j) := by
  rw [item,ite_eq_left f.accepted,act,ite_eq_left h]

theorem Focus.solve (f : Focus D book α J side j γ b (D.ids j) e)
    (h : (D.ids j).1.2 ≤ D.cap) :
    item solver D j =
      emit n (D.mark j) (D.ids j) (solver (problem D j (D.blocks j) (D.ids j))) := by
  rw [item,ite_eq_left f.accepted,act,ite_eq_right (not_lt.mpr h),f.ready.width]

/-! Every emitted patch has a certified block directory and an adequate ambient width. -/
theorem Focus.kept (f : Focus D book α J side j γ b v e) :
    Splice.Sound n (Review.unchanged D j (D.blocks j)).1 := by
  have h : Relay.Valid (Relay.copy D.file D.runs j (D.blocks j) D.width) :=
    ⟨f.ready.directory.indexed,f.slots.room⟩
  rw [← f.ready.width]
  exact Splice.sound_run h

theorem Focus.copied (f : Focus D book α J side j γ b v e) :
    Copies n D.file.tape b (Review.unchanged D j (D.blocks j)).1.1 0 γ.nodes ∧
      (Review.unchanged D j (D.blocks j)).1.1.1 = γ.nodes := by
  have z := Relay.copies f.ready.directory.indexed f.ready.width f.slots.room
    (fun _ h => f.ready.tagged.pivot h)
  rw [f.slots.first,f.slots.last,Nat.add_sub_cancel_left] at z
  constructor
  · unfold Review.unchanged
    rw [f.ready.width]
    exact z
  exact f.count

theorem Prepared.item (t : Prepared D book α J side)
    (issuer : Issuer F) (g : Solves solver) (h : k < D.size) :
    Splice.Sound n (series solver D k) := by
  unfold series
  by_cases a : D.accept k = true
  · obtain ⟨_,_,e,f⟩ := t.focus h a
    let : NeZero (D.ids k).1.1 := ⟨f.nonempty.ne'⟩
    rcases lt_or_ge D.cap (D.ids k).1.2 with q|q
    · rw [f.large q]
      exact f.kept
    rw [f.solve q]
    exact (f.trace issuer g).2.sound
  rw [Review.item,ite_eq_right a,t.width]
  exact Splice.sound_vacant

/-! The address map used in the correctness proof is the prefix length of the executed appends. -/
namespace Prepared
variable (t : Prepared D book α J side)

include t

theorem strip :
    (output solver D).1 = Splice.form n (series solver D) D.size := by
  rw [output,Splice.tape_eq,t.width]
  rfl

theorem sound (issuer : Issuer F) (g : Solves solver) :
    Splice.Sound n (output solver D).1 := by
  rw [t.strip]
  exact Splice.sound (fun _ h => t.item issuer g h)

theorem maps : Monotone (shift solver D) ∧ shift solver D 0 = 0 ∧
    shift solver D D.file.count = (output solver D).1.1.1 := by
  have q := t.directory.indexed.partition
  rw [t.strip]
  exact ⟨Splice.coord_monotone q,Splice.coord_zero q,Splice.coord_last q⟩

theorem covers (h : j < D.size) :
    Splice.Covers (Review.item solver D j).1.1 (output solver D).1.1
      (Splice.offset (series solver D) j) := by
  rw [t.strip]
  exact Splice.covers n (series solver D) h

end Prepared

/-! A component has a single nonempty contribution. All of its interior blocks contribute zero output length. -/
namespace Focus
variable (f : Focus D book α J side j γ b v e)

include f

theorem entry_offset :
    shift solver D b = Splice.offset (series solver D) j := by
  rw [← f.slots.first]
  exact Splice.coord_cut f.ready.directory.indexed.partition f.slots.left.le

theorem cover : Splice.Covers (item solver D j).1.1 (output solver D).1.1 (shift solver D b) := by
  rw [f.entry_offset]
  exact f.ready.covers f.slots.left

theorem flat (h : j < k) (d : k ≤ j + D.blocks j) :
    Splice.offset (series solver D) k =
      Splice.offset (series solver D) j + (item solver D j).1.1.1 := by
  induction k,h using Nat.le_induction with
  | base => exact Splice.offset_add _ _
  | succ k h ih =>
    have z : D.accept k ≠ true := f.slots.skipped f.ready.tagged f.root h d
    have b : (series solver D k).1.1 = 0 := by
      rw [series,item,ite_eq_right z]
      rfl
    rw [Splice.offset_add,b,Nat.add_zero,ih (Nat.le_of_succ_le d)]

theorem length : offsetSize (shift solver D) b γ = (item solver D j).1.1.1 := by
  rw [offsetSize,f.entry_offset,← f.slots.last]
  have h : shift solver D (cut D.runs.1 (j+D.blocks j)) =
      Splice.offset (series solver D) (j+D.blocks j) :=
    Splice.coord_cut f.ready.directory.indexed.partition f.slots.room
  rw [h,f.flat (Nat.lt_add_of_pos_right f.slots.pos) le_rfl,Nat.add_sub_cancel_left]

end Focus

/-! A write is possible only at an accepted, small component. Any two writes of the same coordinate have the same block index. -/
theorem writes {i : ℕ} (d : (item solver D k).2.1 i = true) :
    D.accept k = true ∧ (D.ids k).1.2 ≤ D.cap ∧ D.mark k i = true := by
  by_cases h : D.accept k = true
  · rw [item,ite_eq_left h,act] at d
    split at d
    next _ => exact (Bool.false_ne_true d).elim
    next t => exact ⟨h,le_of_not_gt t,d⟩
  rw [item,ite_eq_right h] at d
  exact (Bool.false_ne_true d).elim

theorem Focus.single (f : Focus D book α J side j γ b v e)
    (u : x ∈ γ.zone) (h : k < D.size)
    (w : (item solver D k).2.1 x.val = true) : k = j := by
  obtain ⟨y,_,q⟩ := writes w
  have d := (f.area x).mp u
  rw [Data.mark,f.ready.width,member_at] at q d
  exact f.ready.tagged.unique f.slots.left f.accepted h y (q.symm.trans d)

theorem Prepared.written (t : Prepared D book α J side) (h : k < D.size)
    (w : (Review.item solver D k).2.1 x.val = true) :
    ∃ γ b, Root α 0 γ b ∧ 0 < γ.nodes ∧ x ∈ γ.zone := by
  obtain ⟨a,_,d⟩ := writes w
  obtain ⟨γ,b,_,g⟩ := t.focus h a
  exact ⟨γ,b,g.root,g.slots.nodes t.directory.indexed,(g.area _).mpr d⟩

theorem Prepared.unwritten (t : Prepared D book α J side) (issuer : Issuer F) (g : Solves solver)
    (x : Fin n) (u : ∀ k < D.size, (Review.item solver D k).2.1 x.val ≠ true) :
    (output solver D).2.1 x.val = D.init x.val ∧ (output solver D).2.2 x.val = (x.val,1,0) := by
  rw [output,t.width]
  exact Splice.unused x.isLt (fun _ h => t.item issuer g h) u

/-! Evaluate the output price and partner arrays on each root without assuming any order of the other roots. -/
theorem Focus.read (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : Solves solver) (s : (D.ids j).1.2 ≤ D.cap)
    (x : Fin n) (u : x ∈ γ.zone) :
    let y := solver (problem D j (D.blocks j) (D.ids j))
    (output solver D).2.1 x.val = prices n (D.ids j) y x.val ∧
      (output solver D).2.2 x.val = ops n (D.ids j) y x.val := by
  have q : (item solver D j).2.1 x.val = true := by
    rw [f.solve s]
    exact (f.area _).mp u
  have h := Splice.applied (r:=item solver D) (fees:=D.init) (l:=D.size) x.isLt
    (fun _ b => f.ready.item issuer g b) f.slots.left q
    (fun _ b v d => v.ne' (f.single u b d))
  rw [f.solve s] at h
  dsimp only
  rw [output,f.ready.width]
  exact h

theorem Focus.idle (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : Solves solver) (s : D.cap < (D.ids j).1.2)
    (x : Fin n) (u : x ∈ γ.zone) :
    (output solver D).2.1 x.val = D.start n x ∧ D.old n x = D.start n x ∧
      (output solver D).2.2 x.val = (x.val,1,0) := by
  have z := f.ready.unwritten issuer g x (by
    intro k h v
    have d := (writes v).2.1
    rw [f.single u h v] at d
    exact s.not_ge d)
  exact ⟨z.1,f.unchanged s _ u,z.2⟩

theorem Prepared.free (t : Prepared D book α J side) (issuer : Issuer F) (g : Solves solver)
    (x : Fin n) (u : x ∉ α.zone) :
    (output solver D).2.1 x.val = D.start n x ∧ (output solver D).2.2 x.val = (x.val,1,0) := by
  apply t.unwritten issuer g
  intro k h v
  obtain ⟨_,_,r,_,w⟩ := t.written h v
  exact u (r.sub w)

/-! A nonempty root is copied exactly or replaced by the certified sparse repair. -/
theorem Focus.rebuilt (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : Solves solver) (s : (D.ids j).1.2 ≤ D.cap) :
    Resolved book solver D.file.tape J (D.old n) (Branched.signs side) (D.start n)
      (fun i => (output solver D).2.1 i.val) (output solver D).1.1
      (output solver D).2.2 (shift solver D) γ b := by
  obtain ⟨V,τ,q,t⟩ := f.task
  have h := (f.execute issuer g q t).2
  have z := f.cover (solver:=solver)
  have y := f.length (solver:=solver)
  rw [f.solve s] at z y
  refine ⟨V,m,inferInstance,e,τ,problem D j (D.blocks j) (D.ids j),q,f.full,f.count,f.input q t,?_,?_⟩
  · exact h.saved f.order z (fun i => f.read issuer g s _ (active e f.full.size i))
  exact (h.length (n:=n) (v:=D.ids j) (w:=D.mark j)).symm.trans y.symm

theorem Focus.ticket (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : Solves solver) :
    Ticket book solver D.file.tape J (D.old n) (Branched.signs side) (D.start n)
      (fun i => (output solver D).2.1 i.val) (output solver D).1.1
      (output solver D).2.2 (shift solver D) γ b := by
  rw [Ticket,ite_eq_right (f.slots.nodes f.ready.directory.indexed).ne']
  rcases lt_or_ge D.cap (D.ids j).1.2 with h|h
  · have z := f.cover (solver:=solver)
    have y := f.length (solver:=solver)
    rw [f.large h] at z y
    exact Or.inl ⟨f.idle issuer g h,z.copy f.copied.1,y.trans f.copied.2⟩
  exact Or.inr (f.rebuilt issuer g h)

/-! The complete spliced transcript gives a ticket for every root, including bare pairs. -/
theorem Prepared.at_root (t : Prepared D book α J side) (u : Root α 0 γ b)
    (z : 0 < γ.nodes) :
    ∃ (j : ℕ) (e : Fin (D.ids j).1.1 ↪ Fin n), Focus D book α J side j γ b (D.ids j) e := by
  obtain ⟨j,l,a⟩ := t.tagged.segment u z
  obtain ⟨e,d⟩ := t.order j
  refine ⟨j,e,t,u,?_,d⟩
  rw [Data.blocks,a.blocks t.tagged u]
  exact a

theorem Prepared.partitioned (t : Prepared D book α J side)
    (issuer : Issuer F) (g : Solves solver) :
    Partitioned book solver D.file.tape J (D.old n) (Branched.signs side) (D.start n)
      (fun i => (output solver D).2.1 i.val) (output solver D).1.1
      (output solver D).2.2 (shift solver D) α 0 := by
  intro γ b u
  by_cases q : γ.nodes = 0
  · rw [Ticket,ite_eq_left q]
    intro x a
    apply t.unwritten issuer g
    intro k h v
    obtain ⟨_,_,r,y,w⟩ := t.written h v
    rw [← (u.unique_axis t.tagged.apart r a w).1,q] at y
    exact Nat.lt_irrefl _ y
  obtain ⟨j,e,f⟩ := t.at_root u (Nat.pos_of_ne_zero q)
  let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
  exact f.ticket issuer g

/-! The accepted top components have pairwise disjoint sets of axes and rows. -/
section

namespace Data
def used (D : Data F) := (range D.size).filter fun i => D.accept i = true
def rows (D : Data F) := (Bands.rowSet D.width D.lit).card
def cols (D : Data F) (j : ℕ) := (D.ids j).1.1
def height (D : Data F) (j : ℕ) := (D.ids j).1.2

theorem live : j ∈ D.used ↔ j < D.size ∧ D.accept j = true := by
  rw [used,mem_filter,mem_range]

theorem bound : D.rows ≤ D.width := by
  simpa [rows] using card_le_univ (Bands.rowSet D.width D.lit)

end Data

namespace Prepared
variable (t : Prepared D book α J side)
include t

theorem short : D.size ≤ 4*D.rows+2 := by
  rw [Data.rows,t.width]
  exact t.directory.short

theorem used_height (u : k ∈ D.used) : 0 < D.height k := by
  obtain ⟨_,_,_,g⟩ := t.focus (Data.live.mp u).1 (Data.live.mp u).2
  exact g.active_rows

theorem apart : (D.used : Set ℕ).PairwiseDisjoint (fun j => widthSet n (D.mark j)) := by
  intro j h k v ne
  obtain ⟨b,c⟩ := Data.live.mp h
  obtain ⟨r,s⟩ := Data.live.mp v
  refine Finset.disjoint_left.mpr ?_
  intro i h₁ h₂
  have u := (mem_filter.mp h₁).2
  have z := (mem_filter.mp h₂).2
  rw [Data.mark,t.width,member_at] at u z
  exact ne (t.tagged.unique r s b c (u.symm.trans z))

theorem apart_lit :
    (D.used : Set ℕ).PairwiseDisjoint (fun j => heightSet n (D.mark j) D.lit) := by
  intro j h k v ne
  have b (j) : heightSet n (D.mark j) D.lit ⊆ widthSet n (D.mark j) :=
    fun _ q => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp q).2.1⟩
  exact Disjoint.mono (b _) (b _) (t.apart h v ne)

end Prepared

end

end NR53.Repair.Actual.Forest.Review
