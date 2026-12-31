import NR53.InitLabPeriodWalkData
import NR53.InitLabPeriodDistrict
import NR53.InitLabPeriodServedSmall
import NR53.InitLabPeriodTaggedTree
import NR53.InitLabPeriodInterior
import NR53.RecoverDirect
import NR53.InitLabPeriodServed

/-! Every level writes its own disjoint chunk. Earlier pages and every occupied index of the input book are preserved. -/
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
open Recovery Recovery.Labels Substitute Substitute.Pool
variable {δ β : ℝ} {p₀ : Recovery.Book.Solver F} {y₀ : Labels.Name (Recovery.Book F)}
  {v₀ : Mem F}
namespace WalkData

theorem cell_write (z : WalkData F) (book : Recovery.Book F) (j : ℕ) :
    z.write book j =
      if z.base ≤ j ∧ j < z.base+z.size then z.page (j-z.base) else book j := by
  unfold write
  generalize z.size = m
  induction m with
  | zero => simp [scan]
  | succ m ih =>
    rw [scan,address]
    by_cases g : j = z.base+m
    · subst j
      rw [store_same,ite_eq_left (by omega),Nat.add_sub_cancel_left]
    rw [store_other _ _ g,ih]
    split_ifs <;> first | rfl | omega

theorem build_step (z : WalkData F) (book : Recovery.Book F) (D : ℕ) :
    z.build book (D+1) = z.advance.build (z.write book) D := by
  rw [build,Function.iterate_succ_apply];rfl

theorem preserve (z : WalkData F) (book : Recovery.Book F) (D : ℕ)
    {j : ℕ} (e : j < z.base) :
    z.build book D j = book j := by
  induction D generalizing z book with
  | zero => rfl
  | succ D ih =>
    rw [build_step,ih,cell_write,ite_eq_right (by omega)]
    exact e.trans_le (Nat.le_add_right _ _)

theorem read (z : WalkData F) (book : Recovery.Book F) (D : ℕ)
    {j : ℕ} (e : j < z.size) :
    z.build book (D+1) (z.address j) = z.page j := by
  rw [build_step,preserve,cell_write,address,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  exact Nat.add_lt_add_left e _

end WalkData
end

/-! The plate partition used by the next level is a genuine simultaneous refinement. Its cells expose exactly the promised stacks. -/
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
namespace WalkData

theorem Districts.next (d : z.Districts a γ s π) (v : z.Aligned a γ)
    (y : z.Finer a τ) (i : Fin n) :
    z.advance.District γ s π (τ i) {k | τ k = τ i} := by
  let j := a.pin i
  have m : i ∈ a.area j := rfl
  obtain ⟨u,p,P,c,h,g,r⟩ := d j (a.fixed i)
  by_cases w : z.openAt j.val = true
  · cases h with
    | flat held _ empty _ =>
      exact ((v.has_head rfl c w held).ne' ((r _ held).1.head.mp (empty _ held))).elim
    | @high _ _ _ _ _ B _ _ _ _ len val b q low _ _ =>
      have t := q.child i m
      rw [y.on_card rfl v c w b m,y.child rfl v c w b q t]
      exact ⟨B.old,B.price,B.parts _,v.lowered rfl c w b q len val t,low _ t,
        Partition.below g b q _ t,r.previous b q len val t⟩
  have f (k : Fin n) (q : k ∈ a.area j) : τ k = j :=
    Fin.ext ((y.read k).symm.trans (v.stays rfl w q))
  have l : {k | τ k = τ i} = a.area j := by
    ext k
    change τ k = τ i ↔ a.pin k = j
    rw [f i m]
    exact ⟨fun p => (y.same k).symm.trans ((congrArg a.pin p).trans (a.fixed i)),f k⟩
  rw [l,f i m]
  exact ⟨u,p,P,v.retained rfl c w,h,g,r⟩

theorem Districts.advance (d : z.Districts a γ s π) (v : z.Aligned a γ) :
    ∃ a' : Partition n, z.advance.Aligned a' γ ∧
      z.advance.Districts a' γ s π ∧ z.Finer a a'.pin := by
  obtain ⟨τ,y⟩ := d.finer v
  have h (i) := d.next v y i
  have all (i) : τ (τ i) = τ i ∧ ∃ k, τ k = τ i ∧ k ≠ τ i := by
    obtain ⟨_,_,_,_,f,_⟩ := h i
    exact ⟨f.held,f.other⟩
  let a' : Partition n :=
    ⟨τ,fun i => (all i).1,fun i w => by
      have m := (all i).2
      rwa [w] at m⟩
  refine ⟨a',⟨v.dim,y.read,v.row⟩,?_,y⟩
  intro i m
  have q := h i
  change τ i = i at m
  rw [m] at q
  exact q

theorem Aligned.display (v : z.Aligned a γ) (v' : z.advance.Aligned a' γ)
    (e : a.area j = L) (c : z.Captured u p L) :
    Displayed (z.layout j.val) a' γ p u j L := by
  refine ⟨v.dim,rfl,v'.pin,?_,v.row,c.price,c.saved⟩
  intro i
  change tab false z.size (fun k => decide (z.owner k = j.val)) i.val = true ↔ _
  rw [tab_in _ _ (v.bound i),decide_eq_true_eq,v.owns,e]

theorem Finer.splits (y : z.Finer a a'.pin) (e : a.area j = L)
    (v : z.Aligned a γ) (c : z.Captured u p L)
    (w : z.openAt j.val = true) (g : B.Points u L) (b : B.Inside s j L P) :
    a'.Splits B L :=
  ⟨fun _ h => y.on_card e v c w g h,fun i => y.owns i e,
    fun _ m => y.child e v c w g b m⟩

/-! Charging each actual page to distinct rows gives the fixed bound for all levels. -/
theorem Districts.afford (d : z.Districts a γ s π) (v : z.Aligned a γ) :
    z.Chargeable := by
  obtain ⟨a',v',_,_⟩ := d.advance v
  intro k h w
  let i : Fin n := ⟨k,h.trans_eq v.dim⟩
  have f : a.pin i = i := (v.owns _ i).mp
    (of_decide_eq_true (Bool.and_eq_true_iff.mp w).1)
  obtain ⟨u,p,P,c,r,g,_⟩ := d i f
  exact v.opened (j:=i) rfl w g.small (v.display v' rfl c)

theorem Districts.later (d : z.Districts a γ s π) (v : z.Aligned a γ)
    (k : ℕ) : (WalkData.advance^[k] z).Chargeable := by
  induction k generalizing z a with
  | zero => exact d.afford v
  | succ k ih =>
    obtain ⟨a',v',d',_⟩ := d.advance v
    rw [Function.iterate_succ_apply]
    exact ih d' v'

theorem Aligned.pool_count (v : z.Aligned a γ) :
    z.pool.card = (Bands.rows γ Set.univ).card := by
  have p := v.dim
  subst n
  have q : γ = fun i : Fin z.size => z.sides i.val := funext (fun i => (v.row i).symm)
  rw [pool,q]

theorem Aligned.assess (v : z.Aligned a γ) :
    z.price = ((n:ℝ)+2) * ((Bands.rows γ Set.univ).card+1:ℝ) := by
  rw [price,v.pool_count,v.dim]

/-! The raw directory is extended beyond all already referenced pages, including those with small-subtree recovery data. -/
section
variable {m₀ : ℕ}

structure Runtime (z : WalkData F) (n m N : ℕ) : Prop where
  size : z.size = n
  tags : z.originals = m
  room : n ≤ z.bound
  width : m+n ≤ N
  slots : 12*(n+1) ≤ N
  space : z.stack.1 ≤ z.base

def Unchanged (z : WalkData F) (c : Recovery.Book F) :=
  Set.EqOn z.stack.2.2 c (Packing.IndexStack.used z.stack)

theorem Runtime.next (v : z.Runtime n m N) : z.advance.Runtime n m N :=
  ⟨v.size,v.tags,v.room,v.width,v.slots,v.space.trans (Nat.le_add_right _ _)⟩

theorem Runtime.range (v : z.Runtime n m N) : 0 < N ∧ n ≤ N ∧ m ≤ N ∧ n+1 ≤ N := by
  have := v.width
  have := v.slots
  omega

theorem Runtime.cap (v : z.Runtime n m N) : z.limit = m+n := by
  rw [limit,v.tags,v.size]

theorem Runtime.rows (_v : z.Runtime n m N) (γ : Fin n → Bool) (L : Set (Fin n)) :
    (Bands.rows γ L).card ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem Unchanged.write (w : z.Unchanged book) (v : z.Runtime n m N) :
    z.advance.Unchanged (z.write book) := by
  intro i h
  have t : i < z.base := lt_of_lt_of_le h.2 v.space
  rw [cell_write,ite_eq_right (by omega)]
  exact w h

theorem Unchanged.build (w : z.Unchanged book) (v : z.Runtime n m N) (D : ℕ) :
    z.Unchanged (z.build book D) := by
  intro i h
  rw [preserve _ _ _ (h.2.trans_le v.space)]
  exact w h

theorem Unchanged.start (z : WalkData F) : z.Unchanged z.stack.2.2 :=
  fun _ _ => rfl

theorem root_read (z : WalkData F) (k : ℕ) (h : k < z.size) :
    z.references k = z.link k := tab_in _ _ h

theorem Captured.low (c : z.Captured u p L) (g : j ∈ L) :
    savedName (z.piles j.val) j.val 0 = savedName (u j) j.val 0 := by
  have r := c.saved _ g
  rw [savedName,savedName,← r.height]
  split
  · rfl
  next h => rw [r.cells _ (Nat.pos_of_ne_zero (Ne.symm h))]

end

end WalkData
end

/-! A tagged two-axis component accepts a direct reply at either orientation, through all unary contractions. -/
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

theorem OpenCard.direct (c : OpenCard B a γ s p u j L t P) (g : TwoAxes L)
    {id : Fin (m+n)} (d : b ∈ centers B.pin L)
    (q : Direct (Q b) id (B.cell b)) :
    Direct (a.session B j L Q) id L := by
  obtain ⟨k,h,o⟩ := c.other
  have e := c.binary g d
  have eq (i : Fin n) (r : i ∈ L) : a.pin i = b :=
    (c.split.on i r).trans (show i ∈ B.cell b from e.symm ▸ r)
  have l : ∀ i ∈ L, (a.family B L).B i j = 0 := by
    intro i u
    apply c.zero
    exact Subtype.ext ((eq i u).trans (eq _ c.held).symm)
  have r : Partition.ray B j L j = 1 := by
    simp [Partition.ray,Spin.atPrice,pinned c.inside c.held]
  apply from_pin (g.only c.held h o)
  intro i a₀ n₀
  rw [e] at q
  obtain ⟨w,s,x,d₀,d₁,b₀⟩ := q i a₀ j c.held n₀
  have s₀ : Use (fun r : a.Tops => Q r.val) (a.active L) {id} w s x
      (d₀ • blade j 0 (axis F i)) := by
    simpa using Use.take (Q:=fun r : a.Tops => Q r.val) (S:=a.active L)
      (k:=⟨b,c.split.fixed d⟩) d.1 b₀ (.empty _)
  have v : blade j (0:F) (axis F i) ∈ Submodule.span F (stars F j L) := by
    rw [blade,zero_smul,zero_add]
    exact in_stars j L _ (fun k n => by simp [axis,show k ≠ i from fun y => n (y.symm ▸ a₀)])
  refine ⟨w,s,_,d₀,d₁,_,_,s₀,rfl,?_⟩
  rw [map_smul,preserve_star (R:=a.hubs B L) r l v]

theorem TaggedTree.direct (f : TaggedTree t₁ γ s p u j L A)
    (g : TwoAxes L) (e : i ∈ L) (y : savedName (u i) j.val 0 = b.val)
    {id : Fin m} (k : t₁.role b = some id) : Direct A (id.castAdd n) L := by
  induction f with
  | @flat p u j L f v =>
    rw [savedName,ite_eq_left (f i e).symm,Fin.val_inj] at y
    subst b
    obtain ⟨i₀,r,z⟩ := v.shelf.other
    rw [Palette.terminal,k]
    exact direct_pair _ _ _ _ (g.only v.shelf.held r z)
  | @high p u j L B a t P Q c _ ih =>
    have d := c.inside.child i e
    apply c.direct g d
    apply ih _ d (by rwa [c.binary g d]) rfl
    exact (bottom_before c.points e (b:=B.pin i) rfl).symm.trans y

/-! An arbitrary unary chain on two physical axes can use the ordinary terminal code. -/
section
open Recovery Recovery.Labels Substitute Substitute.Pool
variable {δ β : ℝ} {p₀ : Recovery.Book.Solver F} {y₀ : Labels.Name (Recovery.Book F)}
  {v₀ : Mem F}

theorem Served.two (h : 0 < N) (f : 0 ≤ β)
    (g : y₀.1.2 = m+n) (id : Fin (m+n)) (i : Fin n)
    (ptr : y₀.2.1 = (false,id.val,i.val))
    (held : j ∈ L) (only : ∀ k ∈ L, k ≠ j → k = i)
    (a : Direct A id L) :
    Served δ p₀ β N D r y₀ A j L p s := by
  intro v w c q
  have e : Gate.plain (y₀,v) = true := by
    simp [Gate.plain,Labels.count,ptr,g,id.isLt]
  refine RepliesAt.endpoint (Labels.terminal (y₀,v)) (width_paid h f r)
    (congrArg Prod.fst ptr) (by rw [Gate.answer,ite_eq_left e])
    (by rw [Gate.permits,ite_eq_left e];trivial) ?_
  obtain ⟨k,t⟩ := Function.ne_iff.mp q.nonzero
  obtain ⟨u,d,_⟩ := q.supported k t
  obtain rfl := only _ u d
  obtain ⟨q,y₁⟩ := Labels.terminal_value (a:=(y₀,v)) id k
    (congrArg (fun z : Pointer => z.2.1) ptr)
    (congrArg (fun z : Pointer => z.2.2) ptr)
  rw [Recovery.Book.responseTo,q,y₁]
  exact (a k u j held d).at_tip d t

end

end

/-! The wrapper may overwrite address zero after all positive directory entries have been filled. Binary leaves use direct links. -/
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

namespace WalkData
variable {book' : Recovery.Book F}

def Published (z : WalkData F) (D : ℕ) (book book' : Recovery.Book F) :=
  0 < z.base ∧ Set.EqOn (z.build book D) book' {i | 0 < i}

theorem Published.next (p : z.Published (D+1) book book') :
    z.advance.Published D (z.write book) book' := by
  rw [Published,build_step] at p
  exact ⟨p.1.trans_le (Nat.le_add_right _ _),p.2⟩

theorem Published.at_page (p : z.Published (D+1) book book') {k : ℕ} (e : k < z.size) :
    book' (z.address k) = z.page k :=
  Eq.trans (Eq.symm (p.2 (show 0 < z.address k from p.1.trans_le (Nat.le_add_right _ _))))
    (z.read book D e)

theorem Published.preserve (p : z.Published D book book') (v : z.Runtime n m N)
    (w : z.Unchanged book) : z.Unchanged book' :=
  fun _i h => Eq.trans (w.build v D h) (p.2 h.1)

namespace Runtime
variable (d : z.Runtime n m N)
include d

theorem direct (h : 0 ≤ β) (v : z.Aligned a γ)
    (e : a.area j = L) (f : z.Captured u p L)
    (c : TaggedTree t₁ γ s p u j L A) (few : (z.bins j.val).1 ≤ 2)
    (g : savedName (u j) j.val 0 = i.val)
    {id : Fin m} (t : t₁.role i = some id) (y : z.roles i.val = id.val) :
    Served δ p₀ β N D r (z.handle book j.val) A j L p s := by
  obtain ⟨k,w,x⟩ := c.certified.shelf.other
  have u₀ := c.certified.shelf.held
  obtain ⟨m₁,l⟩ := v.pair e few u₀ w x
  apply Served.two d.range.1 h d.cap (id.castAdd n) k _ u₀ (m₁.only u₀ w x)
    (c.direct m₁ u₀ g t)
  have no : z.openAt j.val ≠ true :=
    fun r => (of_decide_eq_true (Bool.and_eq_true_iff.mp r).1).not_ge few
  change z.link _ = _
  rw [link,ite_eq_right no,ite_eq_left (show (z.bins j.val).1 < 3 from Nat.lt_succ_of_le few),
    l,label,f.low u₀,g,y]
  rfl

end Runtime

end WalkData

/-! The same code publishes a virtual list or a pointer to an already sealed small subtree at the recorded height. -/
namespace WalkData.Runtime
variable {book' : Recovery.Book F}
  (d : z.Runtime n m N) (stamp : z.Published (D+1) book book')
  (v : z.Aligned a γ) (w₁ : 2 < (z.bins j.val).1)
  (u₀ : z.openAt j.val ≠ true)

include d stamp v w₁ u₀

theorem virtual (h : 0 ≤ β) (e : a.area j = L) (b : z.covers j.val = true) :
    Served δ p₀ β N (D+1) r (z.handle book' j.val)
      (Recover.Virtual.tagged F m p s j L) j L p s := by
  refine Served.virtual_list d.range.1 h d.cap (t:=z.address j.val) ?_ _
    (v.names e) ((v.length e).trans d.range.2.1) (o:=z.stack.2.2 0)
    (d:=(z.stack.2.1 j.val (z.marks j.val)).head) ?_
  · change z.link j.val = _
    rw [link,ite_eq_right u₀,ite_eq_right (show ¬ (z.bins j.val).1 < 3 by omega),
      ite_eq_left b,d.cap]
  change book' _ = _
  have u₁ : z.writeHere j.val ≠ true := fun y => u₀ (Bool.and_eq_true_iff.mp y).2
  rw [stamp.at_page (v.bound j),page,ite_eq_right u₁,closed,ite_eq_left b,d.tags]

def savedAt (z : WalkData F) (j : ℕ) : Labels.Name (Recovery.Book F) :=
  ((z.mass,z.originals),(z.stack.2.1 j (z.marks j)).head,z.stack.2.2)

theorem small {C₀ : ℕ} {R₀ : Region} {A₀ : Tagged F (Fin n) (Fin m)}
    (e : 0 < δ) (b : SubtreeEstimate δ) (sol : Recovery.Book.HandlesTime δ p₀ C₀)
    (archive : z.Unchanged book) (c : z.covers j.val ≠ true)
    (saved : LocalPages (savedAt z j.val) (Packing.IndexStack.used z.stack)
      R₀ (Bands.rows γ L).card (12*(n+1)) A₀ j L p s)
    (x : 0 < (Bands.rows γ L).card) (y : (Bands.rows γ L).card+1 ≤ H) :
    Served δ p₀ (smallFee δ H N) N (D+1) (Bands.rows γ L).card (z.handle book' j.val)
      (extendIds A₀) j L p s := by
  refine Served.small e b sol saved (stamp.preserve d archive) x y
    ((Nat.succ_le_succ (d.rows γ L)).trans d.range.2.2.2) d.slots d.range.2.2.1
    d.cap d.tags (t:=z.address j.val) ?_ (o:=z.stack.2.2 0) (z:=fun _ => 0) ?_
  · change z.link j.val = _
    rw [link,ite_eq_right u₀,ite_eq_right (show ¬ (z.bins j.val).1 < 3 by omega),
      ite_eq_right c,d.cap]
  change book' _ = _
  have u₁ : z.writeHere j.val ≠ true := fun y => u₀ (Bool.and_eq_true_iff.mp y).2
  rw [stamp.at_page (v.bound j),page,ite_eq_right u₁,closed,ite_eq_right c,d.tags]
  rfl

end WalkData.Runtime

end

end NR53.Branched.Rescan.Period
