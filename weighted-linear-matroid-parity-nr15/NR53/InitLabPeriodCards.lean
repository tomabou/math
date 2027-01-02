import NR53.InitLabPeriodMass
import NR53.InitLabPeriodFullSize
import NR53.QuailEntry
import NR53.QuailFit
import NR53.DeckShape
import NR53.InitLabPeriodServed
import NR53.InitLabPeriodTerminated
import NR53.InitLabPeriodVirtual
import NR53.Badge

/-! Convert the selected child classes and exact physical page into the common traversal interface. The depth credit belongs to the input address. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F} {w v : ℤ}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Groups
variable {o : Mem Packing.Info} {val : Mem ℤ} {l₀ : Mem Pointer} {g₀ : Grid F}
open Recovery.Book Recovery.Labels Substitute Substitute.Pool Force
variable {x : LayoutIn F} {r₀ : Recovery.Book.Argument F}
open Recovery.Pins
variable {U₀ : Finset a.Free} {A₀ : Fin n → Tagged F (Fin n) (Fin k)}
  {v₀ : Mem F}

namespace Processed

def log (r₀ : Recovery.Book.Argument F) (j : Fin n) : Recovery.Book.Log F :=
  (shortPage r₀,(Recovery.Book.heavy r₀).data,(shortData r₀).2.2.1,n,j.val)

theorem log_eq (q : Displayed x a γ p u j L) (pg : Recovery.Book.page r₀ = x.page) :
    log r₀ j = shortData (Recovery.Book.loadPage r₀) := by
  rw [q.done pg]
  unfold log shortPage
  have h : (n,j.val) = (Recovery.Book.size r₀,Recovery.Book.pivot r₀) :=
    Prod.ext (q.actual_size pg).symm (q.address pg).symm
  exact congrArg (fun v : ℕ × ℕ => (shortPage r₀,(Recovery.Book.heavy r₀).data,
    (shortData r₀).2.2.1,v)) h

def upper (pr : Processed r₀ a B j L s A₀ U₀)
    (c : OpenCard B a γ s p u j L t P) (l : count r₀ = k)
    (N : ℕ) (d : 0 < D) (b : D ≤ Labels.initial r₀) : Upper.Entry F where
  raw := r₀
  data := log r₀ j
  claim := responseTo (a.session B j L A₀) j r₀.2
  rows := (Bands.rows γ L).card
  width := N
  depth := D
  prepaid := 0
  degree := U₀.card
  V := ↥U₀
  c := requests a B L s A₀ U₀
  tip := tips (a.hubs B L) U₀
  amount i := (Bands.rows γ (B.cell (slotId i))).card
  positive := d
  limit := b
  job := by rw [l];exact pr.job
  actual := by rw [l];exact pr.distribution
  fits := pr.fits c

theorem slot (pr : Processed r₀ a B j L s A₀ U₀)
    (c : OpenCard B a γ s p u j L t P) (l : count r₀ = k)
    (N : ℕ) (d : 0 < D) (b : D ≤ Labels.initial r₀)
    (q : Displayed x a γ p u j L) (pg : Recovery.Book.page r₀ = x.page)
    (i : ↥U₀) (v : Mem F) :
    (pr.upper c l N d b).slot i v =
      ((r₀.1.1,x.2.2.2 (slotId i).val,r₀.1.2.2),v) := by
  change (tab r₀.1 (Recovery.Book.size r₀) (Recovery.Book.child r₀) (slotId i).val,v) = _
  rw [q.actual_size pg,tab_in _ _ (slotId i).isLt,Recovery.Book.child,
    Recovery.Book.link,pg]
  rfl

/-! A ready page has empty deferred storage and its dense dimensions are charged to its own rows. -/
theorem loaded (pr : Processed r₀ a B j L s A₀ U₀)
    (c : OpenCard B a γ s p u j L t P) (l : count r₀ = k)
    (N : ℕ) (d : 0 < D) (b : D ≤ Labels.initial r₀)
    (q : Displayed x a γ p u j L) (pg : Recovery.Book.page r₀ = x.page)
    (rows : 0 < (Bands.rows γ L).card) (h : n ≤ N) :
    (pr.upper c l N d b).Loaded := by
  refine ⟨log_eq q pg,?_,?_,?_,?_,?_,?_⟩
  · intro v
    change Recovery.Book.pending r₀ = true at v
    simp [Recovery.Book.pending,q.sheet_size pg] at v
  · change Recovery.Book.size (loadPage r₀) ≤ N
    rwa [q.done pg,q.actual_size pg]
  · change (Recovery.Book.sheet (loadPage r₀)).1 ≤ N+2
    rw [q.done pg,q.sheet_size pg]
    exact Nat.add_le_add_right h _
  · change (Recovery.Book.heavy (loadPage r₀)).FullSize
    rw [q.done pg]
    exact q.full c pg
  · change (Recovery.Book.heavy (loadPage r₀)).fullRows ≤ 8*(Bands.rows γ L).card
    rw [q.done pg,(q.sizes pg).1]
    omega
  · change (Recovery.Book.heavy (loadPage r₀)).fullWidth ≤ 10*N
    rw [q.done pg,(q.sizes pg).2]
    have y := card_le_univ L.toFinset
    rw [Fintype.card_fin] at y
    have := j.isLt
    omega

end Processed

/-! At most two gate slots are added to the physical row count. Both sides of the search therefore fit their own support. -/
theorem shape_of_rows {x₁ : Recovery.Deck}
    (g : x₁.1 = n+2) (h : n ≤ N) (pos : 0 < (Bands.rows γ L).card)
    (same : x₁.n false = x₁.n true) (d : x₁.Distinct)
    (q : ∀ i : Fin n, x₁.present i.val → x₁.row i.val = true → i ∈ Bands.rows γ L) :
    Upper.Shape (Bands.rows γ L).card N (x₁.pool true F) (x₁.pool false F) := by
  let S := insert n (insert (n+1) ((Bands.rows γ L).image Fin.val))
  have a : S.card ≤ (Bands.rows γ L).card + 2 := by
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ card_image_le)))
  have m : (Bands.rows γ L).card ≤ n := by
    simpa using card_le_univ (Bands.rows γ L)
  have am (i : ℕ) (w : i < x₁.1) (p : x₁.present i) (r : x₁.row i = true) : i ∈ S := by
    simp only [S,mem_insert]
    by_cases e : i < n
    · exact .inr (.inr (mem_image.mpr ⟨⟨i,e⟩,q ⟨i,e⟩ p r,rfl⟩))
    omega
  have f (i : Fin (x₁.n true)) : x₁.atSlot true i.val ∈ S := by
    obtain ⟨k,v,u⟩ := Recovery.Deck.taken i.isLt
    exact am _ k (.inl v) u
  let idx := fun i : Fin (x₁.n true) => (⟨_,f i⟩ : ↥S)
  have ni : Function.Injective idx := fun i j e => Fin.ext
    ((enumerate_spec (x₁.take true) x₁.1).inject _ i.isLt _ j.isLt (congrArg Subtype.val e))
  have nm : x₁.n true ≤ S.card := by simpa using Fintype.card_le_of_injective _ ni
  have tr : x₁.t true ≤ S.card+x₁.n true := by
    apply d.count
    intro i e v
    obtain ⟨k,u,z⟩ := Recovery.Deck.row_of_tail e v
    exact am _ k (.inr z) u
  have tc := d.size false
  refine ⟨pos,m.trans h,same,?_,?_,?_⟩
  · change x₁.n true + x₁.n true ≤ _
    omega
  · change x₁.t true ≤ _
    omega
  · change x₁.t false ≤ _
    omega

/-! The physical page and the actual two-terminal query satisfy every bound for the recursive upper recovery program. -/
namespace Processed

theorem fit (pr : Processed r₀ a B j L s A₀ U₀)
    (c : OpenCard B a γ s p u j L t P) (l : count r₀ = k)
    (N : ℕ) (d : 0 < D) (b : D ≤ Labels.initial r₀)
    (q : Displayed x a γ p u j L) (pg : Recovery.Book.page r₀ = x.page)
    (rows : 0 < (Bands.rows γ L).card) (h : n ≤ N) (w₀ : k ≤ N)
    (size : (Bands.rows γ L).card ≤ Labels.initial r₀)
    (z : ∀ i, s i = Packing.sign (γ i)) (u₀ : Recover.Query p s j L w v (atN n r₀.2)) :
    (pr.upper c l N d b).Fit := by
  have e := q.actual_size pg
  subst n
  obtain ⟨w',u⟩ := c.query u₀
  obtain ⟨d₀,f,ι,b₀⟩ := Packing.transfer (a:=r₀) (q.parts c z pg)
  have t : Typed (Recovery.Book.sheet r₀) (a.hubs B L) (a.active L) B.price s :=
    q.typed c z pg
  have ty : Typed (Recovery.Book.sheet r₀)
      ((a.hubs B L).inputRow (Partition.ray B j L)) (a.active L) B.price s :=
    ⟨t.size,t.gate,t.openAt,t.owns,t.price,t.bit,t.skip⟩
  have fit := b₀.toFields.fit (r:=(Recovery.Book.heavy r₀).base.answer) ty u
  have ty₁ : Typed (shortPage r₀) (a.hubs B L) (a.active L) B.price s :=
    Recovery.Book.typed t
  have o := ty₁.two (Q:=fun i => A₀ i.val) b₀.dim pr.localSet pr.hit pr.slots ⟨fit.zero,fit.grid⟩
  have sh : Upper.Shape (Bands.rows γ L).card N ((shortPage r₀).pool true F)
      ((shortPage r₀).pool false F) := by
    apply shape_of_rows o.dim h rows (o.named.square o.physical o.regular) o.toSites.distinct
    intro i op y
    have m : (a.hubs B L).ofAxis i ∈ a.active L :=
      ty₁.real pr.localSet pr.slots (.inr i) op
    refine Bands.in_rows.mpr ⟨(c.live_iff i).mp m,?_⟩
    have z₁ := ty₁.bit _ m
    rw [y,z i] at z₁
    cases t₀ : γ i <;> simp [t₀,Packing.sign] at z₁ ⊢
  refine ⟨sh,l.trans_le w₀,?_,h,?_,?_⟩
  · change (shortPage r₀).1 ≤ N+2
    rw [o.dim]
    omega
  · have sm : (shortPage r₀).n true+(shortPage r₀).n true ≤ 8*(Bands.rows γ L).card :=
      sh.short
    change (shortPage r₀).n true ≤ 8*Labels.initial r₀
    omega
  · change (shortPage r₀).n true ≤ max 0 U₀.card + 1
    simp [pr.dimension]

end Processed

/-! The page built from an open shelf induces a certified recursive call for the actual test vector. No child list is fixed in advance. -/
section
variable {β δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {y₀ : Labels.Name (Recovery.Book F)} {ids : Keys n k}

theorem Processed.offer (pr : Processed r₀ a B j L s A₀ U₀)
    (c : OpenCard B a γ s p u j L t P) (l : Labels.count r₀ = k)
    (N : ℕ) (d : 0 < D) (b : D ≤ Labels.initial r₀)
    (q : Displayed x a γ p u j L) (pg : Recovery.Book.page r₀ = x.page)
    (real : ∀ i ∈ centers B.pin L, Realizes B.price s (Recover.forget (A₀ i))
      (stars F i (B.cell i)))
    (call : ∀ i ∈ centers B.pin L, Served δ p₀ β N (D-1)
      (Bands.rows γ (B.cell i)).card (r₀.1.1,x.2.2.2 i.val,r₀.1.2.2)
      (A₀ i) i (B.cell i) B.price s) :
    Offers δ p₀ β (pr.upper c l N d b) (CertifiedPage δ p₀ β) := by
  intro (i : ↥U₀) z h
  have n := pr.center c i
  have m := call _ n z _ _ (pr.test_at c i h)
  apply m.step z (pr.slot c l N d b q pg i z).symm
    (Nat.sub_lt d Nat.zero_lt_one) rfl rfl rfl rfl
  intro o e
  change Pins.returned (requests a B L s A₀ U₀) i z o
  apply Pins.from_shot (Q:=A₀ (slotId i)) h e _ (fun _ => rfl)
  change Realizes B.price s _ (stars F (slotId i) ((requests a B L s A₀ U₀).area i))
  rw [pr.slot_area c i]
  exact real _ n

theorem Served.high
    (c : OpenCard B a γ s p u j L t P) (l : y₀.1.2 = k)
    (d : 0 < D) (b : D ≤ y₀.1.1) (nn : 0 ≤ β)
    (q : Displayed x a γ p u j L) (tag : y₀.2.1.1 = true)
    (pg : y₀.2.2 y₀.2.1.2.1 = x.page)
    (rows : 0 < (Bands.rows γ L).card) (h : n ≤ N) (w : k ≤ N)
    (size : (Bands.rows γ L).card ≤ y₀.1.1)
    (z : ∀ i, s i = Packing.sign (γ i))
    (held : ∀ i ∈ centers B.pin L, ids.Holds (B.cell i) (A₀ i))
    (real : ∀ i ∈ centers B.pin L, Realizes B.price s (Recover.forget (A₀ i))
      (stars F i (B.cell i)))
    (call : ∀ i ∈ centers B.pin L, Served δ p₀ β N (D-1)
      (Bands.rows γ (B.cell i)).card (y₀.1,x.2.2.2 i.val,y₀.2.2)
      (A₀ i) i (B.cell i) B.price s) :
    Served δ p₀ β N D (Bands.rows γ L).card y₀ (a.session B j L A₀) j L p s := by
  intro v w' c' a₀
  obtain ⟨U,g⟩ := q.process (r₀:=(y₀,v)) c z held pg l a₀
  refine .inl ⟨g.upper c l N d b,?_,rfl,le_rfl,le_rfl,rfl,le_rfl,fun _ s => s⟩
  exact CertifiedPage.install
    ⟨g.fit c l N d b q pg rows h w size z a₀,g.loaded c l N d b q pg rows h,nn,tag⟩
    (g.offer c l N d b q pg real call)

end

end

/-! When the pass opens an internal page its child links point exactly to the next certified level. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D r m N t k : ℕ}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Labels Substitute Substitute.Pool
variable {δ β : ℝ} {p₀ : Recovery.Book.Solver F} {y₀ : Labels.Name (Recovery.Book F)}
  {v₀ : Mem F}
variable {z : WalkData F} {book : Recovery.Book F}
variable {a' : Partition n} {τ : Fin n → Fin n}

namespace WalkData.Runtime
variable {book' : Recovery.Book F}

theorem internal (d : z.Runtime n m N) (stamp : z.Published (D+1) book book')
    (w : z.openAt j.val = true) (c : OpenCard B a' γ s p u j L t P)
    (v : z.Aligned a γ) (e : a.area j = L) (h : z.Captured u p L)
    (v' : z.advance.Aligned a' γ) (b : D+1 ≤ z.bound) (nn : 0 ≤ β)
    (rows : 0 < (Bands.rows γ L).card) (signs : ∀ i, s i = Packing.sign (γ i))
    (cert : ∀ i ∈ centers B.pin L, Certified t₁.keys B.price s B.old i (B.cell i) (Q i))
    (call : ∀ i ∈ centers B.pin L, Served δ p₀ β N D
      (Bands.rows γ (B.cell i)).card (z.advance.handle book' i.val)
      (Q i) i (B.cell i) B.price s) :
    Served δ p₀ β N (D+1) (Bands.rows γ L).card (z.handle book' j.val)
      (a'.session B j L Q) j L p s := by
  have y : z.link j.val = (true,z.address j.val,0) := by rw [link,ite_eq_left w]
  have f : a.pin j = j := by change j ∈ a.area j;rw [e];exact c.held
  have q : book' (z.link j.val).2.1 = (z.layout j.val).page := by
    rw [y]
    change book' (z.address _) = _
    rw [stamp.at_page (v.bound j),page,v.equation _ f,ite_eq_left w]
  refine Served.high (ids:=t₁.keys) c d.cap (Nat.succ_pos D) b nn (v.display v' e h)
    (congrArg Prod.fst y) q rows d.range.2.1 d.width ((d.rows γ L).trans d.room)
    signs (fun i r => (cert i r).held) (fun i r => (cert i r).shelf.real c.odd) ?_
  intro i m
  change Served _ _ _ _ D _ ((z.bound,z.limit),z.advance.references i.val,book') _ _ _ _ _
  rw [root_read _ _ (v'.bound i)]
  exact call i m

end WalkData.Runtime

/-! The stack contains three kinds of terminal information and one kind of ordinary internal card. -/
section

namespace Stock

variable (c : Stock F)

def side := c.2.1.1
def mark := c.2.1.2.1
def virtual := c.2.1.2.2.1
def indexOf := c.2.1.2.2.2
def saved (j : ℕ) : Labels.Name (Recovery.Book F) :=
  ((c.1.2.1,c.1.1.2),(c.2.2.2.1 j (c.mark j)).head,c.2.2.2.2)

end Stock

def LeafMark (c : Stock F) (t₁ : Palette n m)
    (u : Fin n → Pile F) (j : Fin n) :=
  ∃ i : Fin n, ∃ id : Fin m, savedName (u j) j.val 0 = i.val ∧
    t₁.role i = some id ∧ c.indexOf i.val = id.val

structure ShortCard (c : Stock F) (t₁ : Palette n m) (γ : Fin n → Bool)
    (s p : Fin n → ℤ) (u : Fin n → Pile F) (j : Fin n) (L : Set (Fin n))
    (H : ℕ) (A₀ : Tagged F (Fin n) (Fin m)) : Prop where
  wide : ¬ TwoAxes L
  stop : c.mark j.val = (u j).2.1
  real : c.virtual j.val ≠ true
  localBound : (Bands.rows γ L).card + 1 ≤ H
  mark : ∃ (α : Fin n → Fin m → Prop) (v : Inventory F (Fin m) n),
    (∀ i k, α i k → t₁.role i = some k) ∧ Badge α v s p u j L A₀
  keys : t₁.keys.Holds L (extendIds A₀)
  slot : ∃ R, LocalPages (c.saved j.val) (Packing.IndexStack.used c.2.2) R
    (Bands.rows γ L).card (12*(n+1)) A₀ j L p s

structure LongCard (c : Stock F) (t₁ : Palette n m) (s p : Fin n → ℤ)
    (u : Fin n → Pile F) (j : Fin n) (L : Set (Fin n)) : Prop where
  wide : ¬ TwoAxes L
  stop : c.mark j.val = (u j).2.1
  dummy : c.virtual j.val = true
  cost : ∀ i ∈ L, i ≠ j → t₁.keys.fee (Recover.Virtual.tag m i) = p i + p j
  held : j ∈ L
  other : ∃ i ∈ L, i ≠ j
  full : ∃ t, 0 < t ∧ ∀ i ∈ L, Pile.Same (u i) (virtualPile F i.val j.val t)
  leaf : Shelf s p u j L (leaf F p s j L)

structure PlainCard (B : Plate F n) (s p : Fin n → ℤ)
    (u : Fin n → Pile F) (j : Fin n) (L : Set (Fin n))
    (t : ℕ) (P : FamilyOut F (Fin n)) : Prop where
  held : j ∈ L
  other : ∃ i ∈ L, i ≠ j
  positive : 0 < t
  len : ∀ i ∈ L, (u i).1 = t
  price : ∀ i ∈ L, p i = stretch B.price j t i
  points : B.Points u L
  inside : B.Inside s j L P
  low : Subtrees B s L B.old B.parts
  real : Realizes (stretch B.price j t) s P (stars F j L)

end

end

end NR53.Branched.Rescan.Period
