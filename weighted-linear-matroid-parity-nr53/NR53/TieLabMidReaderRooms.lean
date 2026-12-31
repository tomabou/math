import NR53.TieLabMidReaderTickets
import NR53.SparsePressConnect
import NR53.PageSpotCost
import NR53.StreamRateBuild
import NR53.SparsePressEvents

/-! Build the compact read on a deposited cabinet with zero changes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
section
open Front Phys Phys.Reader Branched Ordinary Phase
open Postorder Postorder.Split Postorder.Split.Pages.Compressed
open Contacts.Remap NR53.Repair.Actual.Forest Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {z : I → Cabinet F} {x : I → Tableau F} {m : I → ℕ} {U : I → ℝ}
  {δ : ℝ} {n d p : ℕ} {y : Cabinet F} {b : Tableau F}

def staging (z : Cabinet F) (x : Tableau F) :=
  sheet 0 0 (deposit z) ((fun _ => 0),fun _ => 0,fun _ => 0)
    ((fun _ => false),fun _ => false) ((fun _ => false),fun _ => false) x

def operand (n : ℕ) (z : Cabinet F) (x : Tableau F) : Pages.Operand F :=
  let y := prior n z x
  (y.1.1.2.1,stageJob n y.1 y.2)

theorem fixed_staging : Fixed F (fun p : Cabinet F × Tableau F => staging p.1 p.2) := by
  let p := Fixed.var (F:=F) (X:=Cabinet F × Tableau F)
  let t := Fixed.num (F:=F) (X:=Cabinet F × Tableau F) 0
  let b := Fixed.bit (F:=F) (X:=Cabinet F × Tableau F) false
  have a := (p.fst.fst.fst.fst.pair t.empty).pair p.fst.snd
  have v := t.empty.pair (t.empty.pair t.empty)
  have l := b.empty.pair b.empty
  exact a.pair (((t.pair (t.pair p.fst.fst.fst.fst.fst.fst.fst)).pair
    (v.pair (l.pair l))).pair p.snd)

def readThin (a : ArchiveIn F) : Pages.Operand F :=
  (a.1.2.1.2.1,boundPacket a.1.1.1.2.2 a.2,a.1.2.2,fun _ => false,fun _ _ => 0)

theorem fixed_readThin : Fixed F (@readThin F _) := by
  let p := Fixed.var (F:=F) (X:=ArchiveIn F)
  have t := p.snd.fst.pair ((p.fst.fst.fst.snd.snd.pair p.snd.snd.fst.snd).pair p.snd.snd.snd)
  exact p.fst.snd.fst.snd.fst.pair
    (t.pair (p.fst.snd.snd.pair ((Fixed.bit false).empty.pair (Fixed.lit 0).empty.empty)))

/-! The input projection reads the same packs with their actual ticket charge. -/
structure ReadBill (δ : ℝ) (n : ℕ) (z : Cabinet F) (x : Tableau F) (U : ℝ) : Prop where
  load : Restart.openTime (staging z x) ≤ U
  entry : archiveBill δ (operand n z x) 0 (Roll.depth (Roll.layer z)) ≤ U

theorem ReadBill.min {u : ℝ} (t : ReadBill δ n y b u) : 1 ≤ u :=
  (Restart.open_bounds _).1.trans t.load

theorem ReaderReady.limit {κ : Replace.Packet F}
    (e : ReaderReady n y b κ) :
    Bounded y.2 n (Roll.depth (Roll.layer y)) := by
  have h := Restart.given_bound e.ready
  change Bounded y.2 (Repair.printed y).1.1 (Roll.depth (Roll.layer y)) at h
  rwa [e.width] at h

theorem paid_thin (g : ∀ i, ReaderReady (m i) (z i)
      (prior (m i) (z i) (x i)).1 (prior (m i) (z i) (x i)).2)
    (t : ∀ i, ReadBill δ (m i) (z i) (x i) (U i)) :
    Paid F (fun i => (z i,x i))
      (fun i => ((prior (m i) (z i) (x i)).1,thin (operand (m i) (z i) (x i)))) U := by
  have p : Budget U := fun i => (t i).min
  have b := (fixed_staging.paid (fun i => (z i,x i)) p).seq
    ((Restart.paid_input (fun i => staging (z i) (x i)) (fun i => (g i).ready)).mono
      (fun i => (t i).load))
  apply (b.fst.snd.pair (b.thenFixed fixed_readThin p)).congr
  intro i
  rw [← (g i).width]
  rfl

/-! Pay a single origin lookup per surviving exception and page. -/
theorem paid_pages (h : 0 < δ) (g : ∀ i, ReaderReady (m i) (z i)
      (prior (m i) (z i) (x i)).1 (prior (m i) (z i) (x i)).2)
    (t : ∀ i, ReadBill δ (m i) (z i) (x i) (U i)) :
    Paid F (fun i => (z i,x i)) (fun i =>
      let a := operand (m i) (z i) (x i)
      ((prior (m i) (z i) (x i)).1,a.2.refreshed,(Pages.update a.1 a.2).1,spots a)) U := by
  let a := fun i => operand (m i) (z i) (x i)
  let M := fun i => (z i).2
  let H := fun i => Roll.depth (Roll.layer (z i))
  have b := paid_thin g t
  have e := b.snd.pair Paid.input.fst.snd
  have y := paid_from_piles h a (fun _ => []) (fun i => (g i).valid)
    M H (fun i => (g i).uses) (fun i => (g i).limit)
  have w := guide_from_piles h a (fun _ => []) (fun i => (g i).valid)
    M H (fun i => (g i).uses) (fun i => (g i).limit)
  have r := e.seq (y.mono (fun i => (t i).entry))
  have s := e.seq (w.mono (fun i => (t i).entry))
  exact b.fst.pair (r.fst.pair (r.snd.pair s))

end

/-! Recover the event certificate on both actual inputs to the sparse postorder. -/
section
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Ordinary Phase NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}
open Contacts.Remap
variable {cuts : Postorder.Split.Table} {pos : Mem ℕ} {out : Raise.Done F}
  {ν : Reprice.Task (Ordinary.Name p S) n}
variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F}

section
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}
  {op : Sparse.Diagonal F} {T : ℕ} {a₀ : Pencil F} {Y₀ : Atlas F}
open Postorder.Split.Pages.Compressed

structure ReadShape (n d : ℕ) (z : Cabinet F) (x : Tableau F) : Prop where
  faithful : Organized (readColors n x) (slips z)
  rows : (Bands.rowSet n x.1.2.1).card = d
  rectangle : Reduce.Peel.area x.1 = Reduce.line d * Reduce.line n

theorem read_shape (u : Holds A w L J S a d v l x)
    (t : Organized (readColors n x) (slips z)) : ReadShape n d z x := by
  obtain ⟨_,_,_,e,h⟩ := u.form
  refine ⟨t,?_,?_⟩
  · rw [← h,Fintype.card_subtype]
    apply congrArg Finset.card
    ext i
    simp only [Bands.rowSet,mem_filter,mem_univ,true_and]
    rw [e.color]
  rw [Reduce.Peel.area,Reduce.Peel.high e,h,e.size]

theorem Receipt.readShape [NeZero n] {k : ℕ} (b : Receipt τ A w L J l v d k z x) :
    ReadShape n d z x := by
  obtain ⟨_,_,u,_⟩ := b.table
  apply read_shape b.holds
  rw [b.aligned_colors]
  exact (b.books.ready (congrArg Prod.fst b.width) b.typed u b.separate).2

theorem Challenge.readShape [NeZero n]
    (e : Challenge τ A c L J l v d old newer labels T cap z x K M) :
    ReadShape n d (Pencil.passes z T T).cabinet x := by
  obtain ⟨_,_,h₀,t,_⟩ := descend_on e.width e.proper e.roots e.separate T
  have j := (book_pass e.width e.proper e.roots e.ordered e.sums T T).books
  apply read_shape e.holds
  rw [e.side]
  exact (j.ready (same_width (terminal_width h₀) e.width) h₀.typed (terminal_roots h₀) t).2

end

/-! Count changes of owner in the deposited stacks with no term quadratic in width. -/
section
open Phys.Reader.Collect.Splitter

theorem ReaderReady.count [NeZero n] (b : ReaderReady n z x κ) :
    κ.1 ≤ 10*n :=
  b.economy.width (e:=Function.Embedding.refl (Fin n)) (c:=0) (l:=κ.1)
    (Nat.zero_add _).le (fun _ _ _ i _ => ⟨i,rfl⟩) (NeZero.pos _)

theorem ReadShape.events (b : ReadShape n d z x)
    (g : ReaderReady n z (prior n z x).1 (prior n z x).2) :
    eventCount (Roll.layer z) ≤ n*(2*d+2) + 2*tickets (deposit z) := by
  have a : Collect.Rapid.Good n (Roll.layer z) := by
    have q := g.ready
    change Collect.Rapid.Good (Repair.printed z).1.1 (Roll.layer z) at q
    rwa [g.width] at q
  have u := Collect.Traffic.total_events (lit:=x.1.2.1) a b.faithful
  rw [b.rows] at u
  rw [eventCount,a.size]
  exact u.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Branched.quick_length g.ready)) _)

theorem ReadShape.opening (b : ReadShape n d z x)
    (g : ReaderReady n z (prior n z x).1 (prior n z x).2) :
    Restart.openTime (staging z x) ≤
      Restart.openingLimit n d (tickets (deposit z)) (Roll.depth (Roll.layer z)) := by
  change readerFee (Roll.layer z) + tickets (deposit z) + Reduce.Peel.area x.1 ≤ _
  refine add_le_add (add_le_add ?_ le_rfl) b.rectangle.le
  have c := b.events g
  have h : (Roll.layer z).1.1.1 = n := g.width
  simp only [readerFee,Restart.readLimit,rate,firstView,h]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega))

end

/-! The reader pays for raw tickets separately from compacted page arithmetic. -/
section
open Postorder.Split.Pages.Compressed
variable {r₀ N₀ H₀ : ℕ} {δ : ℝ}

theorem ReadShape.pages [NeZero n] (b : ReadShape n d z x)
    (g : ReaderReady n z (prior n z x).1 (prior n z x).2) (e : 0 < δ) :
    archiveBill δ (operand n z x) 0 (Roll.depth (Roll.layer z)) ≤
      sparsePrice δ n (10*n) d (2*d) (Roll.depth (Roll.layer z)) :=
  price_mono e le_rfl g.count b.rows.le (Nat.zero_le _) le_rfl

theorem upper_read (a : Rounds.ArchiveSpace r₀ N₀ n d (10*n) H₀)
    (h : R ≤ 165*r₀*N₀*logFactor N₀) (e : 0 < δ) :
    Restart.openingLimit n d R H₀ ≤ 37000*Rounds.trimmedPage δ r₀ N₀ := by
  have w := a.wide
  have l := a.high
  have g : (n:ℝ)+4 ≤ N₀ := by exact_mod_cast (by omega : n+4 ≤ N₀)
  have b : (n:ℝ)*(2*d+2) ≤ r₀*(N₀*(logFactor N₀:ℝ)) := by
    rw [mul_comm]
    exact mul_le_mul (by exact_mod_cast (by omega : 2*d+2 ≤ r₀))
      ((le_trans (by simp) a.widen).trans a.span) (by positivity) (by positivity)
  have t : (R:ℝ) ≤ 165*r₀*N₀*(logFactor N₀:ℝ) := by exact_mod_cast h
  have p : (n:ℝ)+12*(n*(2*d+2)+2*R)+4 ≤ 4000*(r₀*(N₀*(logFactor N₀:ℝ))) := by
    linarith only [g,b,a.span,a.line_le,t,Nat.cast_nonneg (α:=ℝ) R]
  have f : (logFactor n:ℝ)+logFactor H₀ ≤ 9*logFactor N₀ := by
    exact_mod_cast (by have := a.depth;have := logFactor_mono (show n ≤ N₀ by omega);omega :
      logFactor n+logFactor H₀ ≤ 9*logFactor N₀)
  have k := mul_le_mul p f (by positivity) (by positivity)
  have c := mul_le_mul a.rows.1 a.widen (by positivity) (by positivity)
  unfold Restart.openingLimit Restart.readLimit Reduce.line
  push_cast
  linarith only [k,c,t,a.base e,a.line_le,a.atom e,a.rectangle e,Nat.cast_nonneg (α:=ℝ) R]

end

/-! Apply the fixed matrix budget to a sparse read. -/
section
variable {r₀ N₀ : ℕ} {δ : ℝ}

theorem ReadShape.bill [NeZero n] (b : ReadShape n d z x)
    (g : ReaderReady n z (prior n z x).1 (prior n z x).2)
    (a : Rounds.ArchiveSpace r₀ N₀ n d (10*n) (Roll.depth (Roll.layer z)))
    (h : tickets (deposit z) ≤ 165*r₀*N₀*logFactor N₀) (e : 0 < δ) :
    ReadBill δ n z x (37000*Rounds.trimmedPage δ r₀ N₀) := by
  refine ⟨(b.opening g).trans (upper_read a h e),(b.pages g e).trans ((a.pages e).trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) ((Nat.cast_nonneg _).trans (a.short e))

end

end

end NR53.Repair.Actual.Middle
