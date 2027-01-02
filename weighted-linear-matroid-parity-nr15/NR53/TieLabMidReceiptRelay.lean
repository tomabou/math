import NR53.TieLabMidRunChallenge
import NR53.PrefixPrices
import NR53.TieLabPeel

/-! Transport legality between different old groups and discharge the remaining local condition. -/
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

section
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}
  {op : Sparse.Diagonal F} {T : ℕ} {a₀ : Pencil F} {Y₀ : Atlas F}

theorem Exterior.transporting (u : Exterior g π K)
    (d : Internal g D) (h : Carries π P D) :
    Exterior g P (transport D K) := by
  intro i j e t
  obtain ⟨a,b,m,n,v⟩ := transport_trace t
  have f : g a ≠ g b := by rwa [← d _ _ m,← d _ _ n]
  exact (u _ _ f v).trans (add_le_add (h _ _ m) (h _ _ n))

theorem Corrected.exterior
    (b : Corrected (destination ν s out) g π (piles n z) K D Y₀)
    (h : Exterior g π K) :
    Exterior (currentPin n Y₀.1) (evalAt n Y₀.1.1.1.1.2) (transport D K) := by
  obtain ⟨_,u,_⟩ := b.table
  intro i j v
  by_cases e : g i = g j
  · exact u.safe i j e v
  exact h.transporting b.localD b.prices i j e

theorem roots_of_level {V : Grid F} (l : Levelled τ g z V K M) :
    Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M := by
  obtain ⟨_,_,_,_,_,a,t,v,_⟩ := l.listed
  rw [v]
  refine ⟨fun i => by simp [Wedge.home,a.own],t.alt,l.matrix.2.1,t.inject,
    t.trees,?_,t.valid,t.parity⟩
  obtain ⟨P,q⟩ := t.shelves
  intro i r
  have f : {j | Wedge.home a j = i} = {j | a.ofAxis j = a.ofAxis i} := by
    ext j
    exact (show Wedge.home a j = i ↔ a.ofAxis j = a.ofAxis i from by rw [← home_iff,r])
  rw [f]
  have w := q (a.ofAxis i)
  rw [show a.hub (a.ofAxis i) = i from r] at w
  exact ⟨_,w⟩

/-! Read singleton charges through the stored scalar sums after all returns. -/
def statement (n : ℕ) (z : Cabinet F) :=
  tab (0:ℤ) n fun i => Pile.cash (z.2 i) i ((Repair.printed z).2.1 i) (z.1.1.1.2 i)

def settleTable (n : ℕ) (z : Cabinet F) (x : Tableau F) : Tableau F :=
  (x.1,statement n z)

theorem leaf_total {k : ℕ} (v : Measured n k z) (p₀ : Proper n z) :
    leafValues n (settleTable n z x) = leafPrice n z := by
  funext i
  change statement n z i.val = _
  rw [statement,tab_in _ _ i.isLt,p₀]
  exact (v.sums i).cash_eq _ _

theorem untouched [NeZero n] (e : Challenge τ A c L J l v d old newer labels T cap z x K M)
    (a : Corrected (destination ν s out) (currentPin n z)
      (evalAt n z.1.1.1.2) (piles n z) K D Y₀) (i) (r : i ∉ Restart.realm τ) :
    leafPrice n Y₀.1 i = s.run.start n i := by
  have t := e.separate.flat i r
  have q := (e.roots.valid i).head.mpr t
  have y := a.time i
  rw [Repair.length,Repair.length,q,t] at y
  simp only [sum_range_zero,add_zero,Nat.cast_zero,Nat.cast_add,destination] at y
  have f := abs_nonneg (leafPrice n Y₀.1 i - s.run.start n i)
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  omega

/-! Both the pair tolls and protected unit prices have the prescribed values. -/
theorem Challenge.starting_rates [NeZero n]
    (e : Challenge τ A c L J l v d old newer labels T cap z x K M) :
    let a₀ := Pencil.passes z T T
    let s := batch n d p cap v old newer a₀.cabinet x
    Rates (Branched.layout τ) J (s.newCost p c) L (s.run.start n) := by
  obtain ⟨_,_,h₀,t,_⟩ := descend_on e.width e.proper e.roots e.separate T
  have j := (book_pass e.width e.proper e.roots e.ordered e.sums T T).books
  obtain ⟨_,_,_,_,r₀,_⟩ := (e.lower h₀ j t).board
  exact r₀.rates e.observe

theorem Targeted.charges [NeZero n] (b : Targeted τ A c L J l s out ν)
    (e : Challenge τ A c L J l v d old newer labels T cap z x K M)
    (a : Corrected (destination ν s out) (currentPin n z)
      (evalAt n z.1.1.1.2) (piles n z) K D Y₀)
    (f : Rates (Branched.layout τ) J (s.newCost p c) L (s.run.start n)) :
    Rates (Branched.layout τ) J (s.newCost p c) L (leafPrice n Y₀.1) := by
  obtain ⟨_,m,_⟩ := a.table
  constructor
  · intro i
    have q := (m.tolls (.inl i)).trans (b.charged (.inl i)).symm
    simp only [destination,Reprice.Task.fst,Reprice.Task.snd,b.place] at q
    exact q.trans (b.holds.cost.pair i)
  intro i
  exact (untouched e a ((Branched.layout τ).unit i) (by rintro ⟨k,h⟩;exact (Branched.layout τ).apart k i h)).trans (f.solo i)

/-! Expose the post-return reconstruction certificate with the full row coloring. -/
theorem Challenge.tint [NeZero n]
    (e : Challenge τ A c L J l v d old newer labels T cap z x K M)
    (solver : Sparse.Input F → Sparse.Stage F) :
    let a₀ := Pencil.passes z T T
    let s := batch n d p cap v old newer a₀.cabinet x
    readColors n (s.done solver).1 = rowBits n d := by
  obtain ⟨_,_,h₀,t,_⟩ := descend_on e.width e.proper e.roots e.separate T
  have j := (book_pass e.width e.proper e.roots e.ordered e.sums T T).books
  obtain ⟨_,_,_,_,_,k⟩ := (e.lower h₀ j t).board
  have w := k.colors.trans (same_shade (terminal_width h₀))
  rw [row_bits,e.rows] at w
  exact w

structure Receipt [NeZero n] (τ : Reprice.Task (Ordinary.Name p S) n)
    (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h)
    (J : Selection p) (l : Answer) (v : Addr) (d k : ℕ) (z : Cabinet F) (x : Tableau F) :
    Prop where
  width : (Repair.printed z).1 = (n,d)
  bound : d ≤ n
  typed : Proper n z
  measured : Measured n k z
  separate : Separate (Restart.realm τ) (currentPin n z) (piles n z)
  table : ∃ K M, Roots (Recording.label τ) (currentPin n z) (shade n z)
    (evalAt n z.1.1.1.2) (piles n z) K M ∧
      readable n x = Uncut.change K M ∧ Exterior (currentPin n z) (evalAt n z.1.1.1.2) K
  holds : Holds A w L J S (Branched.layout τ) d v l x
  twin : Branched.Twin (Branched.layout τ) (shades n x)
  leaf : leafValues n x = leafPrice n z
  tint : readColors n x = rowBits n d

/-! The final leaf table matches every charge and the old exterior remains legal. -/
set_option maxHeartbeats 720000 in
theorem Targeted.receipt [NeZero n] (b : Targeted τ A c L J l s out ν)
    (e : Challenge τ A c L J l v d old newer labels T cap z x K M)
    (u : Exterior (currentPin n z) (evalAt n z.1.1.1.2) K)
    (a : Corrected (destination ν s out) (currentPin n z)
      (evalAt n z.1.1.1.2) (piles n z) K D Y₀)
    (f : Rates (Branched.layout τ) J (s.newCost p c) L (s.run.start n))
    (m : Measured n (2*T) Y₀.1) (j : readColors n out.1 = rowBits n s.rows) :
    Receipt τ A (s.newCost p c) L J l s.input.1 s.rows (2*T) Y₀.1 (settleTable n Y₀.1 out.1) := by
  obtain ⟨N,v₀,y⟩ := a.table
  have h : Recording.label ν = Recording.label τ := by
    funext i
    simp only [Recording.label,Reprice.Task.name,Reprice.Task.snd,b.place]
  have w : Roots (Recording.label ν) (currentPin n Y₀.1) (shade n Y₀.1)
      (evalAt n Y₀.1.1.1.1.2) (piles n Y₀.1) (transport D K) N := roots_of_level v₀
  rw [h] at w
  have k := leaf_total (x:=out.1) m v₀.typed
  refine ⟨a.width,a.bound,v₀.typed,m,e.separate.preserved e.roots.valid a,
    ⟨_,_,w,y.symm,a.exterior u⟩,⟨b.holds.names,b.holds.mask,b.holds.form,?_⟩,b.twin,k,j⟩
  change Rates _ _ _ _ (leafValues n (settleTable n Y₀.1 out.1))
  rw [k]
  exact b.charges e a f

end

/-! A nonzero on a protected group cannot be an internal edge of its original zero-length pair. -/
section
variable {k : ℕ}

theorem Imported.archived [NeZero n]
    (b : Imported τ α (evalAt n z.1.1.1.2) (Repair.printed z).2.1 x κ M)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (Restart.realm τ) (currentPin n z) (piles n z))
    (p₀ : Proper n z) (h : Exterior (currentPin n z) (evalAt n z.1.1.1.2) K)
    (e : readable n x = Uncut.change K M)
    (y : readColors n x = shade n z)
    (c : Branched.Twin (Branched.layout τ) (shades n x)) :
    Archived (Branched.layout τ) α (evalAt n z.1.1.1.2) x false κ := by
  obtain ⟨Y,B,H,m,o,f,r⟩ := b.saved
  have w : physical (forestForm H B) = Uncut.change K (mat B) := by rw [o];exact r.trans e
  refine ⟨b.sites,Forest.uniform c b.sites.zone.subset b.sites.closed,b.other,b.size,Y,B,H,
    m,?_,f,r⟩
  intro i j q
  have n₀ : ¬ α.together i j := fun t => q (f i j t)
  rw [Retie.read_back m b.size f w _ _ n₀] at q
  have d : currentPin n z i ≠ currentPin n z j := by
    intro d
    by_cases g : i ∈ α.zone
    · exact n₀ ((b.tags i g j).mpr (by rw [p₀,p₀,d]))
    rw [b.sites.zone] at g
    exact q (u.dummy t g d)
  refine ⟨h i j d q,?_⟩
  have z₀ := graded_off u.graded i j q
  change Branched.signs (readColors n x) i + Branched.signs (readColors n x) j = 0
  rw [y]
  cases o₀ : shade n z i <;> cases o₁ : shade n z j <;>
    simp [Branched.signs,o₀,o₁] at z₀ ⊢

/-! The ordered replacement provides all the prerequisites for a second read. -/
theorem Receipt.aligned_colors [NeZero n] (b : Receipt τ A w L J l v d k z x) :
    readColors n x = shade n z := by rw [b.tint,row_bits,b.width]

theorem Receipt.books [NeZero n] (b : Receipt τ A w L J l v d k z x) :
    Books z (currentPin n z) (piles n z) := by
  refine ⟨?_,b.measured.sums,fun _ => le_rfl,fun _ => le_rfl,fun _ => le_rfl⟩
  intro i e
  have h := b.measured.order i
  rw [e] at h
  exact h

theorem Receipt.slice [NeZero n] (b : Receipt τ A w L J l v d k z x) :
    let s := batch n d p 0 v newer newer z x
    ReaderReady n z (prior n z x).1 (prior n z x).2 ∧
      ∃ α Q B, BoardReady τ A w L J l s α Q B := by
  obtain ⟨K,M,u,e,_⟩ := b.table
  have q := congrArg Prod.fst b.width
  have r₀ := congrArg Prod.snd b.width
  obtain ⟨ready,t⟩ := b.books.ready q b.typed u b.separate
  have h : Organized (readColors n x) (slips z) := by rw [b.aligned_colors];exact t
  obtain ⟨r₁,α,Q,B,_,j,_⟩ :=
    Middle.slice q r₀ b.typed b.bound u b.separate ready h b.leaf b.aligned_colors e
      b.holds b.twin 0 newer newer
  exact ⟨r₁,α,Q,B,j⟩

/-! Peel two-axis nodes after returning all trials to their original locations. -/
theorem Receipt.archived [NeZero n] (b : Receipt τ A w L J l v d k z x) :
    ∃ α, Archived (Branched.layout τ) α (evalAt n z.1.1.1.2)
      (prior n z x).1 false (prior n z x).2 := by
  obtain ⟨K,M,u,e,h⟩ := b.table
  have q := congrArg Prod.fst b.width
  obtain ⟨α,m⟩ := detach q b.typed u b.separate b.leaf b.aligned_colors e
  have y := m.archived u b.separate b.typed h e b.aligned_colors b.twin
  have t : Represents (deposit z) v (Branched.layout τ) α := by
    intro i j
    rw [Rescan.Renew.label,Rescan.Renew.label,b.holds.names.tip,b.holds.names.tip]
    exact (m.tags _ (by rw [m.sites.zone];exact ⟨_,rfl⟩) _).symm
  obtain ⟨_,β,q₀,_⟩ := peeled y b.holds t b.twin
  exact ⟨β,q₀⟩

/-! The price-preserving postorder on the restored forest retains the legal exterior form. -/
theorem archive_next [NeZero n] (h : Archived a α P x false κ) :
    ∃ Q, Archived a α Q x true (Retie.next n κ x.2) := by
  obtain ⟨Y,A₀,H,t,l₀,b,u⟩ := h.stored
  obtain ⟨Q,Y',B,H',D,_,t',l',b',e,f,_⟩ :=
    Retie.replay_part (fees:=x.2) t h.length (fun _ => rfl) h.uniform l₀ b
  refine ⟨Q,h.sites,h.uniform,fun i j => (f i j).trans (h.other i j),h.length,
    Y',B,H',t',l',b',?_⟩
  rw [e,u]

theorem Receipt.relay [NeZero n] (b : Receipt τ A w L J l v d k z x) :
    let s := batch n d p 0 v newer newer z x
    ∃ α Q, Archived (Branched.layout τ) α Q s.start true s.tape := by
  obtain ⟨α,h⟩ := b.archived
  obtain ⟨Q,d₀⟩ := archive_next h
  exact ⟨α,Q,d₀⟩

end

end NR53.Repair.Actual.Middle
