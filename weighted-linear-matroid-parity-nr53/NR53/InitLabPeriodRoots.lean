import NR53.InitLabPeriodTrail
import NR53.Stacked
import NR53.RealTrace

/-! Every produced family has valid tag costs and realizes the shelf at its actual outer prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D r m N t k : ℕ}
  {i j : Fin n}
open Matrix Bands
open scoped Classical

section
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

section
variable {c : Stock F}

theorem LongCard.certified (w : LongCard c t₁ s p u j L) :
    Certified t₁.keys p s u j L (Recover.Virtual.tagged F m p s j L) := by
  refine ⟨Keys.Holds.of_smaller Recover.Virtual.empty Recover.Virtual.unit
    (Recover.Virtual.priced w.cost) ?_,?_⟩
  · rintro _ ⟨i,v,rfl⟩
    exact show t₁.keys.owner (Recover.Virtual.tag m i) ∈ L by rw [t₁.virtual];exact v
  rw [Recover.Virtual.forget_tagged]
  exact w.leaf

theorem ShortCard.certified {A₀ : Tagged F (Fin n) (Fin m)}
    (w : ShortCard c t₁ γ s p u j L H A₀) :
    Certified t₁.keys p s u j L (extendIds A₀) := by
  refine ⟨w.keys,?_⟩
  obtain ⟨_,_,_,b⟩ := w.mark
  rw [extend_forget]
  exact b.shelf

theorem Produced.certified (y : Produced c t₁ γ s H p u j L A) :
    Certified t₁.keys p s u j L A := by
  induction y with
  | ordinary _ _ r => exact r.certified
  | compressed r => exact r.certified
  | archived r => exact r.certified
  | opened _ _ r _ ih => exact r.certified ih

theorem PlainCard.card (q : PlainCard B s p u j L t P)
    (v : a.Splits B L) (w : a.Slender γ) (odd : ∀ i, s i % 2 = 1) :
    OpenCard B a γ s p u j L t P :=
  ⟨v,w,odd,q.held,q.other,q.positive,q.len,q.price,q.points,q.inside,q.low,q.real⟩

end

/-! Service assumptions concern the uniform endpoint solver. Targets attach mathematical shelves to executable directory columns. -/
section
variable {c : Stock F} {C₀ : ℕ}

structure Service (δ : ℝ) (p₀ : Recovery.Book.Solver F)
    (C₀ : ℕ) (s : Fin n → ℤ) (γ : Fin n → Bool) : Prop where
  positive : 0 < δ
  estimate : SubtreeEstimate δ
  solution : Recovery.Book.HandlesTime δ p₀ C₀
  color : ∀ i, s i = Packing.sign (γ i)
  odd : ∀ i, s i % 2 = 1

def Responds (z : WalkData F) (book : Recovery.Book F) (δ : ℝ)
    (p₀ : Recovery.Book.Solver F) (N D H : ℕ) (γ : Fin n → Bool)
    (A : Tagged F (Fin n) (Fin (m+n))) (j : Fin n) (L : Set (Fin n))
    (p s : Fin n → ℤ) :=
  ∀ book', z.Published D book book' →
    Served δ p₀ (smallFee δ H N) N D (Bands.rows γ L).card (z.handle book' j.val)
      A j L p s

structure Issuing (z : WalkData F) (book : Recovery.Book F) (c : Stock F)
    (a : Partition n) (γ : Fin n → Bool) (s π : Fin n → ℤ)
    (D m N : ℕ) : Prop where
  base : z.1 = c
  all : z.Districts a γ s π
  names : z.Aligned a γ
  runtime : z.Runtime n m N
  room : D ≤ z.bound
  archive : z.Unchanged book

structure Target (z : WalkData F) (a : Partition n) (γ : Fin n → Bool)
    (π p : Fin n → ℤ) (u : Fin n → Pile F) (j : Fin n) (L : Set (Fin n)) : Prop where
  scope : a.area j = L
  memory : z.Captured u p L
  thin : ThinPile γ u L
  past : Past u π p j L

theorem Target.broad (r : Target z a γ π p u j L) (v : z.Aligned a γ)
    (h : j ∈ L) (other : ∃ i ∈ L, i ≠ j) (w : ¬ TwoAxes L) :
    2 < (z.bins j.val).1 := by
  obtain ⟨i,m,n⟩ := other
  exact lt_of_not_ge (fun b => w (v.pair r.scope b h m n).1)

theorem Target.no_move (r : Target z a γ π p u j L) (b : z.1 = c)
    (h : j ∈ L) (w : c.mark j.val = (u j).2.1) :
    z.openAt j.val ≠ true := by
  have g : z.marks j.val = (z.piles j.val).2.1 :=
    (congrArg (fun y : Stock F => y.mark j.val) b).trans
      (w.trans (r.memory.saved _ h).height)
  exact fun m => (of_decide_eq_true (Bool.and_eq_true_iff.mp m).2).ne g

theorem Target.yes_move (r : Target z a γ π p u j L) (b : z.1 = c)
    (h : j ∈ L) (g : 2 < (z.bins j.val).1) (w : c.mark j.val < (u j).2.1) :
    z.openAt j.val = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true g,decide_eq_true
    (show z.marks j.val < (z.piles j.val).2.1 from
      lt_of_eq_of_lt (congrArg (fun y : Stock F => y.mark j.val) b)
        (w.trans_eq (r.memory.saved _ h).height))⟩

end

end

/-! The terminal alternatives have verified answers on every future archive agreeing on positive page numbers. -/
section
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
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
variable {c : Stock F} {C₀ : ℕ}

namespace Issuing

section
variable (e : Service δ p₀ C₀ s γ)
  (b : Issuing z book c a γ s π (D+1) m N) (v : Target z a γ π p u j L)

include e b v

theorem pair (size : TwoAxes L) (real : LeafMark c t₁ u j)
    (metadata : Assigned t₁ π u j L) (tree : Shelf s p u j L P) (H : ℕ) :
    ∃ A, Produced c t₁ γ s H p u j L A ∧ Responds z book δ p₀ N (D+1) H γ A j L p s := by
  obtain ⟨A,q⟩ := tag_shelf tree e.odd v.scope b.all.slender v.thin v.past metadata
  refine ⟨A,.ordinary size real q,?_⟩
  obtain ⟨i,id,x,y,f⟩ := real
  have w : z.roles i.val = id.val :=
    (congrArg (fun h : Stock F => h.indexOf i.val) b.base).trans f
  intro book' _
  exact b.runtime.direct (smallFee_nn e.positive _ _) b.names v.scope v.memory q
    (b.names.narrow v.scope size) x y w

theorem long (tree : LongCard c t₁ s p u j L) (H : ℕ) :
    Responds z book δ p₀ N (D+1) H γ (Recover.Virtual.tagged F m p s j L) j L p s := by
  have w := v.broad b.names tree.held tree.other tree.wide
  have r : z.covers j.val = true :=
    (congrArg (fun h : Stock F => h.virtual j.val) b.base).trans tree.dummy
  intro book' h
  exact b.runtime.virtual h b.names w (v.no_move b.base tree.held tree.stop)
    (smallFee_nn e.positive _ _) v.scope r

theorem short {A₀ : Tagged F (Fin n) (Fin m)} (tree : ShortCard c t₁ γ s p u j L H A₀) :
    Responds z book δ p₀ N (D+1) H γ (extendIds A₀) j L p s := by
  have f := tree.certified.shelf
  have w := v.broad b.names f.held f.other tree.wide
  have r : z.covers j.val ≠ true := fun g => tree.real
    ((congrArg (fun h : Stock F => h.virtual j.val) b.base).symm.trans g)
  have u₀ := b.names.roomy v.scope w v.thin.small
  obtain ⟨R,q⟩ := tree.slot
  rw [← b.base] at q
  intro book' h
  exact b.runtime.small h b.names w (v.no_move b.base f.held tree.stop)
    e.positive e.estimate e.solution b.archive r q u₀ tree.localBound

end

/-! All children of the same interior plate share the refined partition, side masks and reader archive. -/
section
variable (e : Service δ p₀ C₀ s γ)
  (b : Issuing z book c a γ s π (D+1) m N) (v : Target z a γ π p u j L)
  (tree : PlainCard B s p u j L t P)

include e b v tree

theorem descend (w : z.openAt j.val = true) :
    ∃ a' : Partition n,
      Issuing z.advance (z.write book) c a' γ s π D m N ∧
      OpenCard B a' γ s p u j L t P ∧
      ∀ i ∈ centers B.pin L, Target z.advance a' γ π B.price B.old i (B.cell i) := by
  obtain ⟨a',r,d,f⟩ := b.all.advance b.names
  have h := f.splits v.scope b.names v.memory w tree.points tree.inside
  refine ⟨a',⟨b.base,d,r,b.runtime.next,Nat.le_of_succ_le b.room,
    b.archive.write b.runtime⟩,tree.card h d.slender e.odd,?_⟩
  intro i g
  exact ⟨h.cell i g,
    b.names.lowered v.scope v.memory w tree.points tree.inside tree.len tree.price g,
    Partition.below v.thin tree.points tree.inside i g,
    v.past.previous tree.points tree.inside tree.len tree.price g⟩

theorem process (wide : ¬ TwoAxes L) (more : c.mark j.val < (u j).2.1)
    (child : ∀ i ∈ centers B.pin L, ∀ {a' : Partition n},
      Issuing z.advance (z.write book) c a' γ s π D m N →
      Target z.advance a' γ π B.price B.old i (B.cell i) →
      ∃ A, Produced c t₁ γ s H B.price B.old i (B.cell i) A ∧
        Responds z.advance (z.write book) δ p₀ N D H γ A i (B.cell i) B.price s) :
    ∃ A, Produced c t₁ γ s H p u j L A ∧ Responds z book δ p₀ N (D+1) H γ A j L p s := by
  have r := v.broad b.names tree.held tree.other wide
  have w := v.yes_move b.base tree.held r more
  obtain ⟨a',b',q,y⟩ := descend e b v tree w
  have ok (i) (h : i ∈ centers B.pin L) := child i h b' (y i h)
  let Q (i : Fin n) := if h : i ∈ centers B.pin L then (ok i h).choose
    else t₁.terminal F p s j L
  have f (i) (h : i ∈ centers B.pin L) :
      Produced c t₁ γ s H B.price B.old i (B.cell i) (Q i) ∧
      Responds z.advance (z.write book) δ p₀ N D H γ (Q i) i (B.cell i) B.price s := by
    rw [show Q i = _ from dite_eq_left h]
    exact (ok i h).choose_spec
  refine ⟨_,.opened (Q:=Q) wide more q (fun i h => (f _ h).1),?_⟩
  intro book' g
  exact b.runtime.internal g w q b.names v.scope v.memory b'.names b.room
    (smallFee_nn e.positive H N) (b.names.roomy v.scope r v.thin.small)
    e.color (t₁:=t₁) (fun i h => (f i h).1.certified) (fun i h => (f i h).2 _ g.next)

end

end Issuing

/-! A target trail is implemented by the concrete wavefront traversal, with every admissible response coming from one shared archive. -/
theorem Trail.issue (r : Trail c t₁ γ s π H D p u j L)
    (e : Service δ p₀ C₀ s γ)
    (b : Issuing z book c a γ s π D m N) (v : Target z a γ π p u j L) :
    ∃ A, Produced c t₁ γ s H p u j L A ∧ Responds z book δ p₀ N D H γ A j L p s := by
  induction r generalizing z book a with
  | ordinary size real metadata tree =>
    exact Issuing.pair e b v size real metadata tree H
  | compressed tree =>
    exact ⟨_,.compressed tree,Issuing.long e b v tree H⟩
  | archived tree =>
    exact ⟨_,.archived tree,Issuing.short e b v tree⟩
  | opened wide more tree _ ih =>
    refine Issuing.process e b v tree wide more ?_
    exact fun i g _ x a => ih i g x a

/-! The existing root display identifies the owner, prices, and current stacks without querying an auxiliary representation. -/
section
variable {x : Cabinet F} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))} {Ω : Form F (Fin n → F)}
namespace Stock

def install (c : Stock F) (x : Cabinet F) : WalkData F :=
  (c,c.2.2.1+1,x.1.1.1.1.2.1,x.1.1.1.2,x.2)

def directory (c : Stock F) (x : Cabinet F) (D : ℕ) :=
  ((c.install x).references,(c.install x).build c.2.2.2.2 D)

def bound (c : Stock F) := c.1.2.2

def axisPrice (n : ℕ) (x : Cabinet F) := evalAt n x.1.1.1.2

structure Present (c : Stock F) (x : Cabinet F) (R : Hubs D₀ G)
    (γ : Fin n → Bool) (D m N : ℕ) : Prop where
  size : c.1.1.1 = n
  tags : c.1.1.2 = m
  depth : D ≤ c.bound
  room : n ≤ c.bound
  tags_fit : m+n ≤ N
  width : 12*(n+1) ≤ N
  side : ∀ i : Fin n, c.side i.val = γ i
  depth_valid : ∀ i, TrueDepth (piles n x i)
  thin : ∀ k, ThinPile γ (piles n x) {i | R.ofAxis i = k}

theorem Present.runtime (v : c.Present x R γ D m N) :
    (c.install x).Runtime n m N :=
  ⟨v.size,v.tags,v.room,v.tags_fit,v.width,Nat.le_succ _⟩

theorem Present.captured (c : Stock F) (x : Cabinet F) (L : Set (Fin n)) :
    (c.install x).Captured (piles n x) (axisPrice n x) L :=
  ⟨fun _ _ => Pile.Same.refl _,fun _ _ => rfl⟩

variable [Fintype U]

theorem Present.current (v : c.Present x R γ D m N) (y : Stacked R x pieces) :
    (c.install x).Aligned (Partition.ofHubs R) γ :=
  ⟨v.size,fun i => y.root.data.hub i,v.side⟩

theorem Present.target (v : c.Present x R γ D m N) (y : Stacked R x pieces) (k : G) :
    Target (c.install x) (Partition.ofHubs R) γ (leafPrice n x) (axisPrice n x)
      (piles n x) (R.hub k) {i | R.ofAxis i = k} := by
  refine ⟨Partition.hub _ _,Present.captured ..,v.thin k,?_⟩
  intro i h
  refine ⟨v.depth_valid i,?_⟩
  rw [leafPrice,startPrices,(Phys.printed y.root.data).1,Wedge.home,
    show R.ofAxis i = k from h]
  rfl

theorem Present.issuing (v : c.Present x R γ D m N) (y : Stacked R x pieces) :
    Issuing (c.install x) c.2.2.2.2 c (Partition.ofHubs R) γ (Front.paint n x.1.1)
      (leafPrice n x) D m N := by
  refine ⟨rfl,?_,v.current y,v.runtime,v.depth,WalkData.Unchanged.start _⟩
  intro j h
  let k := R.ofAxis j
  have q := v.target y k
  have w : R.hub k = j := h
  rw [← w,Partition.hub]
  exact ⟨_,_,pieces k,q.memory,y.saved k,q.thin,q.past⟩

end Stock
end

end

end NR53.Branched.Rescan.Period
