import NR53.TieLabMidTrialNew
import NR53.TieLabMidOriginal

/-! Reconstruct old block coefficients using the peeled packet and the original stacks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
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

def incoming (n : ℕ) (z : Cabinet F) (x : Tableau F) :=
  let y := prior n z x
  Transit.former y.1.1.2.1 (stageJob n y.1 y.2) z.2

theorem incoming_correct [NeZero n] (q : (Repair.printed z).1.1 = n)
    (rd : ReaderReady n z (prior n z x).1 (prior n z x).2)
    (e : Proper n z)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (c : Separate (Set.range (Branched.layout τ).leg) (currentPin n z) (piles n z))
    (f : leafValues n x = leafPrice n z) (j : readColors n x = shade n z)
    (r₀ : readable n x = Uncut.change K M)
    (h : Holds A w L J S (Branched.layout τ) d v l x)
    (tw : Branched.Twin (Branched.layout τ) (shades n x)) :
    Transit.RunsAs (incoming n z x) (Transit.bases n (prior n z x).2 (prior n z x).2.1) := by
  obtain ⟨_,i⟩ := detach q e u c f j r₀
  obtain ⟨_,m⟩ := (strip i h tw).2.1
  obtain ⟨_,_,_,k,w,_⟩ := m.saved
  have a : Transit.Sane n (prior n z x).2 := Transit.sane k.taped m.size
  let _ : NeZero (stageJob n (prior n z x).1 (prior n z x).2).width := ‹NeZero n›
  exact Transit.former_correct rd.valid rd.uses ⟨a.address,a.zero⟩

/-! Store the transferred trials with the matrix produced by the new physical contact blocks. -/
section
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}
  {O : Form F (Fin n → F)} {op : Sparse.Diagonal F}

theorem Renewed.outgoing [NeZero n] (v : Renewed s a α β Q P B A₁ G D O out op) :
    Transit.RunsAs (Transit.future n out.2)
      (Transit.bases n out.2.1 out.2.1.1) := by
  obtain ⟨_,k⟩ := v.joined.kept
  exact Transit.future_correct (Transit.sane k.taped v.joined.count) v.sound

def retake (n : ℕ) (z : Cabinet F) (x : Tableau F) (d : ℕ)
    (out : Raise.Done F) (op : Sparse.Diagonal F) (labels : Mem ℕ) (R : ℕ) :=
  discharge n d labels out R
    (Transit.transfer R (incoming n z x) (Transit.future n out.2) op z.1.2.2)

end

/-! The stored trials and the corrected prices and tableau correspond to a single change of basis. -/
section
variable {op : Sparse.Diagonal F}

theorem Refreshed.retaken [NeZero n]
    (v : Refreshed τ ν z K (Old.basis n (prior n z x).2 (prior n z x).2.1)
      s out G D labels) (f : ∀ i, Line op G i)
    (a₀ : Transit.RunsAs (incoming n z x)
      (Transit.bases n (prior n z x).2 (prior n z x).2.1))
    (a₁ : Transit.RunsAs (Transit.future n out.2)
      (Transit.bases n out.2.1 out.2.1.1)) :
    let y := retake n z x s.rows out op labels R
    Corrected (destination ν s out) (currentPin n z) (evalAt n z.1.1.1.2) (piles n z) K D y ∧
    Rows (Transit.axisRow n z.1.2.2) R D y.1 := by
  refine ⟨v.option _ _,le_rfl,fun k w => ?_⟩
  exact Transit.transported (f:=z.1.2.2) (κ:=(prior n z x).2) (κ':=out.2.1) a₀ a₁ f v.newBasis w

end

/-! One visible end of each changed real pair suffices for the local row bound. -/
section
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}
  {op : Sparse.Diagonal F} {T : ℕ} {a₀ : Pencil F} {Y₀ : Atlas F}

def Sees (z : Cabinet F) (a : Layout p S n) (old newer : Mem Bool) (T cap : ℕ) : Prop :=
  ∀ i : Fin p, old i.val ≠ newer i.val → ∃ b,
    VisibleAt z (shade n z) T cap (a.leg (i,b))

theorem Terminal.exposed (w : Terminal z T (initial n z K) (Recording.label τ)
      (Uncut.change K M) a₀ C N)
    [NeZero n] (s₀ : Sliced τ a₀.cabinet C N x s α Q B D)
    (r₀ : BoardReady τ A (s.oldCost p c) L J l s α Q B)
    (seen : Sees z (Branched.layout τ) s.input.old s.input.next T s.cap) :
    exposedPairs s (Branched.layout τ) := by
  intro i h
  obtain ⟨b,g⟩ := seen i (fun e => h (by simp [Raise.Input.inc,e]))
  let j := (Branched.layout τ).leg (i,b)
  have m : j ∈ α.zone := by rw [r₀.sites.zone]; exact ⟨_,rfl⟩
  refine ⟨b,?_⟩
  rw [cell_members s₀.keyed r₀.tags m]
  have e : (fun j : Fin n => s.raw.2.1 j.val) = shade n z :=
    s₀.colors.trans (same_shade (terminal_width w))
  rw [e]
  exact w.cells _ _ g

/-! The input and local subproblem for middle-band repricing. -/
structure Challenge [NeZero n] (τ : Reprice.Task (Ordinary.Name p S) n)
    (A : Mat F r p) (c : Fin p → ℤ) (L : Prices r h)
    (J : Selection p) (l : Answer) (v : Addr) (d : ℕ)
    (old newer : Mem Bool) (labels : Mem ℕ) (T cap : ℕ)
    (z : Cabinet F) (x : Tableau F) (K : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  width : (Repair.printed z).1.1 = n
  rows : (Repair.printed z).1.2 = d
  bound : d ≤ n
  proper : Proper n z
  roots : Roots (Recording.label τ) (currentPin n z) (shade n z)
    (evalAt n z.1.1.1.2) (piles n z) K M
  separate : Separate (Set.range (Branched.layout τ).leg) (currentPin n z) (piles n z)
  ordered : Bands.Ordered n z
  sums : ∀ i : Fin n, Pile.Sums i.val (z.2 i.val)
  label : ∀ i, labels i.val = (Recording.label τ i).val
  leaf : leafValues n x = leafPrice n z
  side : readColors n x = shade n z
  physical : readable n x = Uncut.change K M
  holds : Holds A (markedCost c (chosen p old)) L J S (Branched.layout τ) d v l x
  twin : Branched.Twin (Branched.layout τ) (shades n x)
  observe : Observe J (chosen p old) (chosen p newer)
  seen : Sees z (Branched.layout τ) old newer T cap

structure Lower [NeZero n] (τ : Reprice.Task (Ordinary.Name p S) n)
    (A : Mat F r p) (c : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (l : Answer) (z : Cabinet F) (x : Tableau F)
    (s : Raise.Batch F) (K : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  reader : ReaderReady n z (prior n z x).1 (prior n z x).2
  board : ∃ α Q B D, BoardReady τ A (s.oldCost p c) L J l s α Q B ∧
    Sliced τ z K M x s α Q B D
  small : exposedPairs s (Branched.layout τ)

/-! The actual descent and sparse read give all the prerequisites for the existing local solver. -/
theorem Challenge.lower [NeZero n]
    (e : Challenge τ A c L J l v d old newer labels T cap z x K M)
    (w : Terminal z T (initial n z K) (Recording.label τ)
      (Uncut.change K M) a₀ C N)
    (b : Books z (currentPin n a₀.cabinet) (piles n a₀.cabinet))
    (t : Separate (Set.range (Branched.layout τ).leg)
      (currentPin n a₀.cabinet) (piles n a₀.cabinet)) :
    Lower τ A c L J l a₀.cabinet x (batch n d p cap v old newer a₀.cabinet x) C N := by
  have y := terminal_width w
  have q := same_width y e.width
  have r₀ := (congrArg Prod.snd y).trans e.rows
  obtain ⟨a,h⟩ := b.ready q w.typed (terminal_roots w) t
  have o : Organized (readColors n x) (slips a₀.cabinet) := by rw [e.side];exact h
  have f := e.leaf.trans w.start.symm
  have u := e.side.trans (same_shade y).symm
  have j := e.physical.trans w.physical.symm
  obtain ⟨reader,α,Q,B,D,p₀,s₀⟩ :=
    slice q r₀ w.typed e.bound (terminal_roots w) t a o f u j e.holds e.twin cap old newer
  exact ⟨reader,⟨α,Q,B,D,p₀,s₀⟩,w.exposed s₀ p₀ e.seen⟩

/-! Record the actual sparse input and output requirements for the middle pass. -/
def supplement (z : Cabinet F) (R : ℕ) (Z : Grid F) : Cabinet F :=
  ((z.1.1,R,Z),z.2)

def workplace (solver : Sparse.Input F → Sparse.Stage F) (n : ℕ)
    (z : Cabinet F) (x : Tableau F) (s : Raise.Batch F) (labels : Mem ℕ) (R : ℕ) (Z : Grid F) :=
  retake n (supplement z R Z) x s.rows (s.done solver) (Review.output solver s.run).2.2 labels R

structure Duty (n : ℕ) (z : Cabinet F) (x : Tableau F)
    (s : Raise.Batch F) (out : Raise.Done F) : Prop where
  reader : ReaderReady n z (prior n z x).1 (prior n z x).2
  solve : Review.Ready s.run
  status : Runs.Short.Sound (clip n s.rows out.1 out.2.1) out.2.2.1 out.2.2.2
  count : out.2.1.1 ≤ 10*n
  pages : out.2.2.1.1 ≤ 6*s.rows

structure Targeted [NeZero n] (τ : Reprice.Task (Ordinary.Name p S) n)
    (A : Mat F r p) (c : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (l : Answer) (s : Raise.Batch F) (out : Raise.Done F)
    (ν : Reprice.Task (Ordinary.Name p S) n) : Prop where
  holds : Holds A (s.newCost p c) L J S (Branched.layout τ) s.rows s.input.1 l out.1
  twin : Branched.Twin (Branched.layout τ) (shades n out.1)
  place : ν.place = τ.place
  charged : Tolls ν (leafValues n out.1)

/-! The local solver and its trial transfer agree with a single linear map. -/
set_option maxHeartbeats 900000 in
theorem Lower.retaken [NeZero n] (b : Lower τ A c L J l z x s K M)
    (q : (Repair.printed z).1.1 = n) (a : (Repair.printed z).1.2 = s.rows)
    (d₀ : s.rows ≤ n) (e : Proper n z)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (Set.range (Branched.layout τ).leg) (currentPin n z) (piles n z))
    (f : leafValues n x = leafPrice n z) (j : readColors n x = shade n z)
    (r₀ : readable n x = Uncut.change K M)
    (h : Holds A w L J S (Branched.layout τ) d v l x)
    (tw : Branched.Twin (Branched.layout τ) (shades n x))
    (lab : ∀ i, labels i.val = (Recording.label τ i).val)
    (m : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (issuer : Issuer F) (g : Solves solver) (R : ℕ) (Z : Grid F) :
    let y := workplace solver n z x s labels R Z
    Duty n z x s (s.done solver) ∧
      ∃ ν D, Targeted τ A c L J l s (s.done solver) ν ∧
        Corrected (destination ν s (s.done solver)) (currentPin n z) (evalAt n z.1.1.1.2)
          (piles n z) K D y ∧ Rows (Transit.axisRow n Z) R D y.1 := by
  obtain ⟨α,Q,B,D,h₀,k⟩ := b.board
  have side : shade n z = rowBits n s.rows := by rw [row_bits,a]
  obtain ⟨w₀,y⟩ := k.revised u t f d₀ side lab h₀ m b.small issuer g
  obtain ⟨ν,G,D₀,p₀,lines⟩ := y.result
  rw [← before_change q e u t f j r₀ h tw] at p₀
  have r₁ := incoming_correct q b.reader e u t f j r₀ h tw
  obtain ⟨_,_,_,_,_,_,_,o⟩ := h₀.renewed m b.small issuer g
  have ready : Review.Ready s.run := ⟨r,p,n,inferInstance,S,_,α,_,_,h₀.prepared m b.small⟩
  have tint : shades n (s.done solver).1 = shades n x :=
    congrArg Branched.signs (y.tint.trans j.symm)
  have new : Refreshed τ ν (supplement z R Z) K
      (Old.basis n (prior n z x).2 (prior n z x).2.1) s (s.done solver) G D₀ labels :=
    ⟨p₀.place,p₀.charged,p₀.short,p₀.newBasis,p₀.option⟩
  refine ⟨⟨b.reader,ready,p₀.short,y.count,y.pages⟩,ν,D₀,
    ⟨w₀,?_,p₀.place,p₀.charged⟩,new.retaken (x:=x) (R:=R) lines r₁ o.outgoing⟩
  rwa [tint]

/-! Reattach all the saved levels to the result of the lower-band calculation. -/
def rollback (solver : Sparse.Input F → Sparse.Stage F) (n : ℕ)
    (a₀ : Pencil F) (x : Tableau F) (s : Raise.Batch F) (labels : Mem ℕ) (T : ℕ) :=
  rewind T a₀.saved (2*T) (workplace solver n a₀.cabinet x s labels (2*T) a₀.trials)

set_option maxHeartbeats 900000 in
theorem Challenge.rollback_at [NeZero n]
    (e : Challenge τ A c L J l v d old newer labels T cap z x K M)
    (w : Terminal z T (initial n z K) (Recording.label τ)
      (Uncut.change K M) a₀ C N)
    (b : Books z (currentPin n a₀.cabinet) (piles n a₀.cabinet))
    (t : Separate (Set.range (Branched.layout τ).leg)
      (currentPin n a₀.cabinet) (piles n a₀.cabinet))
    (issuer : Issuer F) (g : Solves solver) :
    let s := batch n d p cap v old newer a₀.cabinet x
    Duty n a₀.cabinet x s (s.done solver) ∧
      ∃ ν D, Targeted τ A c L J l s (s.done solver) ν ∧
        Corrected (destination ν s (s.done solver)) (currentPin n z) (evalAt n z.1.1.1.2)
          (piles n z) K D (rollback solver n a₀ x s labels T) := by
  have y := terminal_width w
  have q := same_width y e.width
  have r₀ := (congrArg Prod.snd y).trans e.rows
  obtain ⟨duty,ν,D,h₀,v₀,o⟩ := (e.lower w b t).retaken q r₀ e.bound w.typed
    (terminal_roots w) t (e.leaf.trans w.start.symm) (e.side.trans (same_shade y).symm)
    (e.physical.trans w.physical.symm) e.holds e.twin e.label e.observe issuer g (2*T) a₀.trials
  have side : shade n z = rowBits n d := by rw [row_bits,e.rows]
  obtain ⟨D₀,y₀⟩ := w.resume _ _ (show shade n z = rowBits n d from side) D _ v₀ o
  exact ⟨duty,ν,D₀,h₀,y₀⟩

end

end NR53.Repair.Actual.Middle
