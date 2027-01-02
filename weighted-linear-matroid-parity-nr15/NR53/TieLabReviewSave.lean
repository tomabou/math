import NR53.TieLabRosterLabels

/-! A repricing request carries the directory, raw board, owner and partner arrays, new leaf prices and row threshold. -/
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

section
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n}
variable [NeZero n]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable [NeZero m] {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}

abbrev Data (F : Type) :=
  (Fast.Input F × Flip.Board F) × (Mem ℕ × Mem ℕ) × Mem ℤ × ℕ

namespace Data
variable (D : Data F)
abbrev file := D.1.1.1
abbrev runs := D.1.1.2
abbrev raw := D.1.2
abbrev lit := D.1.2.2.1
abbrev width := D.1.1.1.width
abbrev heads := D.2.1.1
abbrev mates := D.2.1.2
abbrev init := D.2.2.1
abbrev cap := D.2.2.2
abbrev size := D.runs.1.1
def key (k : ℕ) := blockKey D.heads D.file D.runs k
def accept (k : ℕ) := begins D.heads D.file D.runs k
def blocks (k : ℕ) := blockCount D.heads D.file D.runs k
def mark (k : ℕ) := members D.width D.heads (D.key k)
def ids (k : ℕ) := roster D.width (D.mark k) D.lit
def old (n : ℕ) (i : Fin n) := D.file.table.2 i.val
def start (n : ℕ) (i : Fin n) := D.init i.val

end Data

variable {D : Data F}

structure Prepared (D : Data F) (book : Layout p S n) (α : Spin.Structure (Fin n))
    (J : Matrix (Fin n) (Fin n) F) (side : Fin n → Bool) : Prop where
  directory : Directory n D.lit D.file D.runs
  tags : Tags α D.heads
  layout : Aligned book α
  size : D.file.count = α.nodes
  kept : ∃ P Y A, Kept (orderTag n D.file.tape).Known true 0 α (D.old n) P (Branched.signs side) Y A ∧
    RawAt α A J
  board : Flip.Encodes D.raw J side
  twin : Twin book (Branched.signs side)
  names : LegNames book D.file.root D.mates
  fees : ∃ (h : ℕ) (U : Selection p) (w : Fin p → ℤ) (L : Prices r h), Rates book U w L (D.start n)
  rise : ∀ i, D.old n i ≤ D.start n i
  small : ∀ i, D.old n i ≠ D.start n i →
    (heightSet n (members n D.heads (D.heads i.val)) D.lit).card ≤ D.cap

theorem Prepared.width (t : Prepared D book α J side) : D.width = n := t.directory.actual

theorem Prepared.tagged (t : Prepared D book α J side) : Tagged n α D.heads D.file D.runs := by
  obtain ⟨_,_,_,q,_⟩ := t.kept
  exact Forest.tagged t.tags t.directory.indexed q t.size

theorem Prepared.order (t : Prepared D book α J side) (j : ℕ) :
    ∃ e : Fin (D.ids j).1.1 ↪ Fin n, Ranked (D.ids j) (D.mark j) D.lit e := by
  unfold Data.ids
  rw [t.width]
  exact ranked _ _ _

end

/-! One accepted block determines the row-first enumeration and the exact interval of the corresponding old tree. -/
section
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}
variable [NeZero n]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}

section
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}

structure Focus (D : Data F) (book : Layout p S n) (α : Spin.Structure (Fin n))
    (J : Matrix (Fin n) (Fin n) F) (side : Fin n → Bool) (j : ℕ)
    (γ : Spin.Structure (Fin n)) (b : ℕ) (v : Addresses) (e : Fin m ↪ Fin n) : Prop where
  ready : Prepared D book α J side
  root : Root α 0 γ b
  slots : Segment D.runs γ b j (D.blocks j)
  order : Ranked v (D.mark j) D.lit e

theorem Prepared.focus (t : Prepared D book α J side) (h : j < D.size) (d : D.accept j = true) :
    ∃ (γ : Spin.Structure (Fin n)) (b : ℕ) (e : Fin (D.ids j).1.1 ↪ Fin n), Focus D book α J side j γ b (D.ids j) e := by
  obtain ⟨_,_,u,s⟩ := t.tagged.beginning h d
  obtain ⟨e,g⟩ := t.order j
  exact ⟨_,_,e,t,u,s,g⟩

namespace Focus
variable (f : Focus D book α J side j γ b v e)
include f

theorem full : Entire e γ := by
  have g := f.order
  rw [Data.mark,f.ready.width] at g
  exact f.slots.entire f.ready.tagged f.root g

theorem active_rows : 0 < v.1.2 := by
  obtain ⟨_,_,_,z,_⟩ := f.ready.kept
  rw [← f.order.prefix]
  exact f.slots.loaded f.ready.directory f.root f.full z f.ready.size

theorem nonempty : 0 < m := f.active_rows.trans_le f.order.bound

theorem area (i : Fin n) : i ∈ γ.zone ↔ D.mark j i.val = true := by
  rw [f.full.size]
  exact f.order.domain _

theorem limits : γ.nodes ≤ 10*m ∧ D.blocks j ≤ 4*v.1.2+2 := by
  obtain ⟨_,_,_,h,_⟩ := f.ready.kept
  obtain ⟨_,_,z⟩ := f.root.tape h
  have t : b+γ.nodes ≤ D.file.count := by rw [f.ready.size];simpa using f.root.limits.2
  obtain ⟨q,w⟩ := f.ready.directory.piece f.nonempty f.full z t
  have r := w _ _ f.slots.room (fun _ u => f.slots.slice f.ready.directory.indexed u)
  rw [f.order.prefix] at r
  exact ⟨q,r⟩

theorem unchanged (q : D.cap < v.1.2) : ∀ i ∈ γ.zone, D.old n i = D.start n i := by
  intro i z
  by_contra a
  have u := f.ready.small _ a
  have w := (f.slots.class_of f.ready.tagged f.root i).mp z
  change D.key j = _ at w
  rw [← w] at u
  have m : members n D.heads (D.key j) = D.mark j := by rw [Data.mark,f.ready.width]
  rw [m,f.order.rows] at u
  exact q.not_ge u

end Focus

end

/-! The first projection feeds the same numerical labels, tolls, signs and board to the single-tree solver. -/
section
variable [NeZero m] {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}

section

def shrink (D : Data F) (j l : ℕ) (v : Addresses) :=
  Relay.request D.file D.runs j l v.1.1 v.2.1 v.2.2

def gather (D : Data F) (v : Addresses) (t : Replace.Packet F × Fast.Ranges) : Sparse.Input F :=
  (((emptyPage v.1.1 v.1.2 (remap v D.file.root) (localFees v D.file.table.2) t.1,t.2),
    Forest.display D.raw v),remap v D.mates,localFees v D.init)

def problem (D : Data F) (j l : ℕ) (v : Addresses) :=
  gather D v (Relay.run (shrink D j l v))

namespace Focus
variable (f : Focus D book α J side j γ b v e)
include f

theorem valid : Relay.Valid (shrink D j (D.blocks j) v) :=
  ⟨f.ready.directory.indexed,f.slots.room⟩

theorem lower : Relay.base (shrink D j (D.blocks j) v) = b :=
  f.slots.first

theorem count : Relay.count (shrink D j (D.blocks j) v) = γ.nodes := by
  change cut D.runs.1 (j+D.blocks j) - cut D.runs.1 j = γ.nodes
  rw [f.slots.first,f.slots.last,Nat.add_sub_cancel_left]

theorem task :
    ∃ (V : Selection p) (τ : Reprice.Task (↥V) m), Placed book τ e ∧ Tolls τ (D.start n ∘ e) := by
  obtain ⟨_,_,_,h,_⟩ := f.ready.kept
  obtain ⟨_,_,_,_,t⟩ := f.ready.fees
  exact f.root.task f.ready.layout h.taped.built f.full t

end Focus

end

/-! The selected rows implement ordinary restriction of every saved column, including zero entries. -/
namespace Focus
variable (f : Focus D book α J side j γ b v e)

include f

theorem clip :
    Back.Clip e (orderTag n D.file.tape)
      (orderTag m (problem D j (D.blocks j) v).file.tape) b := by
  let r := shrink D j (D.blocks j) v
  have a : Relay.base r = b := f.lower
  rw [← a]
  refine f.valid.clip f.ready.width f.order.size f.order.index ?_
  intro o h
  have z : o < γ.nodes := h.trans_eq f.count
  obtain ⟨x,u,g⟩ := f.ready.tagged.pin f.root (Nat.le_add_right _ o) (Nat.add_lt_add_left z _)
  obtain ⟨i,rfl⟩ := f.full.size.subset u
  change ∃ i : Fin m, Fast.peak D.file (Relay.base r+o) = (e i).val
  exact ⟨i,by rw [a,g]⟩

theorem input (q : Placed book τ e) (t : Tolls τ (D.start n ∘ e)) :
    PieceIn e τ D.file.tape b (D.old n) (Branched.signs side) (D.start n) J
      (problem D j (D.blocks j) v) := by
  have r := f.order
  have u := r.tones f.ready.board
  have g := q.twins f.ready.twin
  rw [u] at g
  refine ⟨f.clip,r.bound,fun i => (r.fee _ i).symm,t,g,u,fun i => f.ready.rise _,
    ⟨r.size,?_,f.limits.2⟩,f.valid.indexed,r.label f.ready.names q,
    r.display f.ready.board,r.partner f.ready.names q,r.padded _⟩
  exact f.count.trans_le f.limits.1

end Focus

/-! Extract the information required to place a single-tree result back in the ambient archive. -/
structure Report (m a : ℕ) (result : Sparse.Stage F) : Prop where
  width : (page result).width = m
  count : (page result).count ≤ 10*m
  blocks : result.1.1.2.1.1 ≤ 4*a+2
  good : Fast.Good (page result) result.1.1.2
  pins : ∀ o < (page result).count, Fast.peak (page result) o < m
  peers : ∀ i : Fin m, (result.2 i.val).1 < m

theorem report {X : Type} [Fintype X] {τ : Reprice.Task X m}
    {η : Spin.Structure (Fin m)} {p' π' : Fin m → ℤ}
    {K C : Matrix (Fin m) (Fin m) F} {M : (Fin m → F) →ₗ[F] (Fin m → F)}
    (v : Sparse.ValidOutput τ y η p' π' K C M result) :
    Report m y.rows result := by
  obtain ⟨κ,π₀,q,G,w,op,h,z,t,rfl⟩ := v.realizes
  refine ⟨rfl,z.length,z.count,z.good _ _,?_,fun i =>
    (show (op i.val).1 = (Gauge.peer τ i).val from t.partner i).trans_lt (Fin.isLt _)⟩
  obtain ⟨γ,D,R,_,_,_,_,_,_,_,d⟩ := h.pending
  obtain ⟨_,_,_,a,_⟩ := d.saved
  intro o b
  obtain ⟨i,_,u,_⟩ := a.taped.colors (Nat.zero_le o)
    (by rw [Nat.zero_add,← d.size];exact b)
  exact (show (κ.2.1.2 o).1 = i.val from u).trans_lt i.isLt

/-! Each actual request for a small component admits the certified sparse trace and a bounded output directory. -/
theorem Focus.execute (f : Focus D book α J side j γ b v e)
    (issuer : Issuer F) (g : Solves solver) (q : Placed book τ e)
    (t : Tolls τ (D.start n ∘ e)) :
    let x := problem D j (D.blocks j) v
    Sparse.Trace m v.1.2 x (solver x) ∧ Report m v.1.2 (solver x) := by
  obtain ⟨_,_,_,h,u⟩ := f.ready.kept
  obtain ⟨_,_,d,r⟩ := f.root.kept h u
  obtain ⟨a,_,_,_,z⟩ := (f.input q t).result issuer g q f.full f.count
    (f.root.close f.ready.layout.closed) r d (Branched.sign_odd _)
  exact ⟨a,report z⟩

theorem Focus.trace (f : Focus D book α J side j γ b v e)
    (issuer : Issuer F) (g : Solves solver) :
    let x := problem D j (D.blocks j) v
    Sparse.Trace m v.1.2 x (solver x) ∧ Report m v.1.2 (solver x) := by
  obtain ⟨_,_,q,t⟩ := f.task
  exact f.execute issuer g q t

/-! A successful local solve expands all archive rows, reads each local price and translates each partner address. -/
def grow (n : ℕ) (v : Addresses) (r : Sparse.Stage F) :=
  Relay.expand (page r) r.1.1.2 n v.2.1 v.2.2

def prices (n : ℕ) (v : Addresses) (r : Sparse.Stage F) :=
  tab 0 n (fun i => (page r).table.2 (v.2.2 i))

def ops (n : ℕ) (v : Addresses) (r : Sparse.Stage F) : Sparse.Diagonal F :=
  tab (0,0,0) n (fun i =>
    let t := r.2 (v.2.2 i)
    (v.2.1 t.1,t.2))

def emit (n : ℕ) (w : Mem Bool) (v : Addresses) (r : Sparse.Stage F) : Splice.Patch F :=
  (Splice.publish (Relay.run (grow n v r)),w,prices n v r,ops n v r)

theorem Report.tape (h : Report m a result) (q : Ranked v w lit e) :
    Back.Inserted e (orderTag n (emit n w v result).1.1) (orderTag m (page result).tape) 0 :=
  Relay.inserted h.good h.width q.index h.pins

theorem Report.length (h : Report m a result) :
    (emit n w v result).1.1.1 = (page result).count := Relay.count_expand h.good

theorem Report.sound (h : Report m a result) :
    Splice.Sound n (emit n w v result).1 :=
  Splice.sound_run (Relay.valid_expand h.good)

/-! Coordinates from an expanded result are certified after all later appends. -/
theorem prices_at (g : Ranked v w lit e) (result : Sparse.Stage F) (i : Fin m) :
    prices n v result (e i).val = (page result).table.2 i.val := by
  rw [prices,tab_in _ _ (e i).isLt,g.index.reverse]

theorem ops_at (g : Ranked v w lit e) (h : Report m a result) :
    AtPiece e (ops n v result) result.2 := by
  intro i
  let j : Fin m := ⟨_,h.peers i⟩
  refine ⟨j,rfl,?_⟩
  simp only [ops,tab_in _ _ (e i).isLt,g.index.reverse]
  exact Prod.ext (g.index.forward j) rfl

theorem Report.saved (h : Report m a result) (g : Ranked v w lit e)
    (cover : Splice.Covers (emit n w v result).1.1 κ d)
    {f : Mem ℤ} {op : Sparse.Diagonal F}
    (u : ∀ i : Fin m, f (e i).val = prices n v result (e i).val ∧
      op (e i).val = ops n v result (e i).val) :
    Saved e result (fun i => f i.val) κ d op := by
  refine ⟨cover.insert (h.tape g),fun i => (u i).1.trans (prices_at g _ _),?_⟩
  intro i
  obtain ⟨j,t,y⟩ := ops_at g h i
  exact ⟨j,t,(u i).2.trans y⟩

end

end

end NR53.Repair.Actual.Forest.Review
