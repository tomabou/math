import NR53.FileMotion
import NR53.FileLimit
import NR53.RollPopCost

/-! A recursive scan of the stacks produces a postorder list. It visits a whole group once and skips flat groups. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}

abbrev Line (F : Type) := Replace.Directive × Mem F
abbrev Input (F : Type) := Layer F × Replace.Packet F
abbrev State (F : Type) := (Layer F × Layer F) × Line F × Bool × Replace.Packet F

def area (z : Layer F) (j : ℕ) : Mem Bool := tab false z.1.1.1 fun i =>
  active z i && decide (z.1.2.1 i = j)

def column (z : Layer F) (j : ℕ) (mask : Mem Bool) := tab (0:F) z.1.1.1 fun i =>
  if mask i then (Pile.top (z.2.2 i)).2.2.1 + (if i = j then 1 else 0) else 0

def line (z : Layer F) (j : ℕ) : Line F :=
  let m := area z j
  let l := (z.2.2 j).1
  ((j,(fun _ => 0),z.2.1 j - l,l,m),column z j m)

def isolate (z : Layer F) (m : Mem Bool) (b : Bool) : Layer F :=
  (z.1,z.2.1,tab (blankPile F) z.1.1.1 fun i =>
    if m i then (if b then z.2.2 i else blankPile F)
    else (if b then blankPile F else z.2.2 i))

def kids (z : Layer F) : Layer F :=
  let m := area z (pivot z)
  let l := (z.2.2 (pivot z)).1
  ((z.1.1,tab 0 z.1.1.1 (fun i => if m i then (Pile.top (z.2.2 i)).2.1 else 0),z.1.2.2),
    tab 0 z.1.1.1 (fun i => if m i then z.2.1 i + adjust i (pivot z) l else 0),
    tab (blankPile F) z.1.1.1 fun i => if m i then Pile.pop (z.2.2 i) else blankPile F)
def tail (z : Layer F) := isolate z (area z (pivot z)) false

def addLine (b : Replace.Packet F) (r : Line F) : Replace.Packet F :=
  (b.1+1,(b.2.1.1,store b.2.1.2 b.1 r.1),store b.2.2 b.1 r.2)

def beginAt (z : Layer F) (w : Replace.Packet F) : State F :=
  ((kids z,tail z),line z (pivot z),false,w)

def enter (x : Input F × ℕ) :=
  (if pending x.1.1 then 2 else 0,beginAt x.1.1 x.1.2)

def ask (x : State F) : Input F :=
  (if x.2.2.1 then x.1.2 else x.1.1,x.2.2.2)

def put (x : State F × Replace.Packet F) : State F :=
  (x.1.1,x.1.2.1,true,if x.1.2.2.1 then x.2 else addLine x.2 x.1.2.1)

def pipe : FanFold (Input F) (Replace.Packet F) (State F) :=
  ⟨Prod.snd,enter,ask,put,fun w => w.2.2.2,fun x => x.1.1.1.1.1 + 1,fun _ => 1⟩

def walk (e : ℕ) (z : Layer F) (b : Replace.Packet F) := pipe.visit e (z,b)
def push (z : Layer F) (b : Replace.Packet F) := addLine b (line z (pivot z))

theorem done (w : pending z = false) :
    walk (e+1) z b₀ = (b₀,z.1.1.1+3) := by
  simp [walk,pipe,FanFold.visit,enter,w,FanFold.follow,beginAt]
  omega

theorem step (w : pending z = true) :
    walk (e+1) z b₀ =
      let y := walk e (kids z) b₀
      let x := walk e (tail z) (push z y.1)
      (x.1,y.2+x.2+z.1.1.1+5) := by
  simp only [walk,pipe,FanFold.visit,enter,w,ite_true,FanFold.follow,
    ask,beginAt,put,Bool.false_eq_true,ite_false,push,Nat.add_zero]
  congr 1
  omega

/-! A restricted layer shows the current pin and the stack of each included axis. Outside it, only the zero height matters. -/
section

structure Covers (z : Layer F) (a : Fin n → Fin n) (p : Fin n → ℤ)
    (h : Fin n → Pile F) (S : Set (Fin n)) : Prop where
  size : z.1.1.1 = n
  head : ∀ i, a i ∈ S → z.1.2.1 i.val = (a i).val
  price : ∀ i, a i ∈ S → z.2.1 i.val = p i
  old : ∀ i, a i ∈ S → Pile.Same (z.2.2 i.val) (h i)
  off : ∀ i, a i ∉ S → (z.2.2 i.val).2.1 = 0

namespace Covers
variable (m : Covers z a p h S)
include m

theorem active_iff (i : Fin n) :
    active z i.val = true ↔ a i ∈ S ∧ 0 < (h i).2.1 := by
  rw [active,decide_eq_true_eq]
  by_cases r : a i ∈ S
  · simp [(m.old i r).height,r]
  simp [m.off i r,r]

theorem which (g : j ∈ S) (r : ∀ i ∈ part a j, 0 < (h i).2.1) (i : Fin n) :
    area z j.val i.val = true ↔ a i = j := by
  rw [area,m.size,tab_in _ _ i.isLt,Bool.and_eq_true,decide_eq_true_eq,m.active_iff]
  constructor
  · rintro ⟨⟨v,_⟩,e⟩
    exact Fin.ext ((m.head _ v).symm.trans e)
  · intro e
    have v : a i ∈ S := e.symm ▸ g
    exact ⟨⟨v,r i e⟩,(m.head _ v).trans (congrArg Fin.val e)⟩

theorem quiet (v : ∀ i, a i ∈ S → (h i).2.1 = 0) : pending z = false := by
  rw [Roll.pending,m.size]
  split
  · rfl
  next h =>
    have r : pick z < n := by
      rcases largest_bound (active z) (fun _ => 0) z.1.1.1 with b|b
      · exact b.trans_eq m.size
      change pick z = 0 at b
      omega
    apply Bool.eq_false_iff.mpr
    intro w
    have t := (m.active_iff ⟨_,r⟩).mp w
    exact (v _ t.1).not_gt t.2

theorem choose (v : ¬∀ i, a i ∈ S → (h i).2.1 = 0) :
    pending z = true ∧ ∃ i, a i ∈ S ∧ 0 < (h i).2.1 ∧ pivot z = (a i).val := by
  push Not at v
  obtain ⟨i,u,w⟩ := v
  have b : active z (pick z) = true := (largest_spec _ (fun _ => 0) z.1.1.1 i.val
    (i.isLt.trans_eq m.size.symm) ((m.active_iff i).mpr ⟨u,Nat.pos_of_ne_zero w⟩)).1
  have r : pick z < n := by
    rcases largest_bound (active z) (fun _ => 0) z.1.1.1 with t|t
    · exact t.trans_eq m.size
    change pick z = 0 at t
    have := i.isLt;omega
  have t := (m.active_iff ⟨_,r⟩).mp b
  exact ⟨by simp [Roll.pending,m.size,show n ≠ 0 by omega,b],⟨_,r⟩,t.1,t.2,m.head _ t.1⟩

end Covers

end

/-! An actual selected pin identifies its entire cell. The sibling request preserves every other stack, pin and price. -/
section

structure AtHead (z : Layer F) (a : Fin n → Fin n) (p : Fin n → ℤ)
    (h : Fin n → Pile F) (S : Set (Fin n)) (j : Fin n) (d : Plate F n)
    (t : ℕ) : Prop extends Covers z a p h S where
  mem : j ∈ S
  fixed : a j = j
  chosen : pivot z = j.val
  len : ∀ i ∈ part a j, (h i).1 = t
  stretch : ∀ i ∈ part a j, p i = Wedge.stretch d.price j t i
  points : d.Points h (part a j)

namespace AtHead
variable (m : AtHead z a p h S j d t)
include m

theorem here (v : a i = j) : a i ∈ S := v.symm ▸ m.mem

theorem mask (i : Fin n) : area z (pivot z) i.val = true ↔ a i = j := by
  rw [m.chosen]
  exact m.which m.mem m.points.exists_at _

theorem tip (v : a i = j) :
    Pile.top (z.2.2 i.val) = Pile.top (h i) :=
  (m.old _ (m.here v)).last (by
    rw [(m.old _ (m.here v)).height]
    exact m.points.exists_at i v)

theorem length : (z.2.2 j.val).1 = t :=
  (m.old _ (m.here m.fixed)).len.trans (m.len _ m.fixed)

theorem rest : Covers (tail z) a p h (S \ {j}) := by
  refine ⟨m.size,fun _ v => m.head _ v.1,fun _ v => m.price _ v.1,?_,?_⟩
  · intro i v
    simp only [tail,isolate,m.size,tab_in _ _ i.isLt,m.mask,show a i ≠ j from v.2,
      ↓reduceIte,Bool.false_eq_true]
    exact m.old i v.1
  · intro i v
    simp only [tail,isolate,m.size,tab_in _ _ i.isLt,m.mask,↓reduceIte,Bool.false_eq_true]
    split
    · rfl
    next w => exact m.off _ (fun g => v ⟨g,w⟩)

end AtHead

end

/-! Popping the selected positive group exposes its child data and the prices at formation. -/
namespace AtHead
variable (m : AtHead z a p h S j d t)

include m

theorem oldPrice (v : a i = j) : (down z).2.1 i.val = d.price i := by
  simp only [down,below,m.chosen,m.size,tab_in _ _ i.isLt,m.head i (m.here v),v,ite_true,
    m.price i (m.here v),m.length,m.stretch i v]
  by_cases r : i = j
  · simp [r,adjust,Wedge.stretch]
  simp [adjust,Wedge.stretch,← Fin.ext_iff,r,Ne.symm r]

theorem column_at (i : Fin n) :
    (line z (pivot z)).2 i.val = vector j d (part a j) i := by
  simp only [line,column,m.size,tab_in _ _ i.isLt,m.mask,vector]
  split
  next v =>
    rw [m.tip v,m.points.coeff _ v,ite_eq_left (show i ∈ part a j from v),m.chosen]
    by_cases w : i = j
    · simp [axis,w]
    simp [axis,← Fin.ext_iff,w,Ne.symm w]
  next v => exact (ite_eq_right (show i ∉ part a j from v)).symm

theorem inner (r : d.Inside s j (part a j) P) :
    Covers (kids z) d.pin d.price d.old (centers d.pin (part a j)) := by
  have e (i : Fin n) : d.pin i ∈ centers d.pin (part a j) ↔ a i = j :=
    ⟨fun h => r.subset _ h rfl, r.child _⟩
  refine ⟨m.size,?_,?_,?_,?_⟩
  · intro i h
    have v := (e _).mp h
    simp [kids,m.size,m.mask,v,m.tip v,m.points.head _ v]
  · intro i h
    have v := (e _).mp h
    rw [← m.oldPrice v]
    simp only [kids,m.size,tab_in _ _ i.isLt,m.mask,v,ite_true]
    simp [down,below,m.chosen,m.size,m.head _ (m.here v),v]
  · intro i h
    have v := (e _).mp h
    simp only [kids,m.size,tab_in _ _ i.isLt,m.mask,v,ite_true]
    have g := m.points.from_old i v
    exact ((m.old _ (m.here v)).prev (by
      rw [(m.old _ (m.here v)).height]; exact m.points.exists_at _ v)).trans
      ⟨g.len.symm,g.height.symm,fun _ h => (g.cells _ (by rwa [g.height])).symm⟩
  · intro i h
    simp only [kids,m.size,tab_in _ _ i.isLt,m.mask,mt (e i).mpr h,ite_false]
    rfl

end AtHead

/-! Appending a node stores its exact mask, pin, length, price and normalized coefficient column. Later writes preserve all earlier entries. -/
structure Prefix (b₀ b₁ : Replace.Packet F) : Prop where
  len : b₀.1 ≤ b₁.1
  flags : ∀ i < b₀.1, b₁.2.1.2 i = b₀.2.1.2 i
  rows : ∀ i < b₀.1, b₁.2.2 i = b₀.2.2 i

theorem Prefix.refl (b : Replace.Packet F) : Prefix b b :=
  ⟨le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Prefix.trans (g : Prefix b₀ b₁) (r : Prefix b₁ b₂) : Prefix b₀ b₂ :=
  ⟨g.len.trans r.len,fun i q => (r.flags _ (q.trans_le g.len)).trans (g.flags i q),
    fun i q => (r.rows _ (q.trans_le g.len)).trans (g.rows i q)⟩

theorem Prefix.append (z : Layer F) (b : Replace.Packet F) : Prefix b (push z b) :=
  ⟨Nat.le_succ _,fun _ a => store_other _ _ a.ne,fun _ a => store_other _ _ a.ne⟩

theorem AtHead.entry (m : AtHead z a p h S j d t) (q : Prefix (push z b₀) b₁) :
    (Branched.orderTag n b₁).Known b₀.1 (part a j) π d.price s (t:ℤ) j
      (vector j d (part a j)) A₀ := by
  let κ := Branched.orderTag n b₁
  have g : b₀.1 < (push z b₀).1 := Nat.lt_succ_self _
  have l : b₀.1 < b₁.1 := g.trans_le q.len
  have f : κ.flags b₀.1 = (line z (pivot z)).1 :=
    (q.flags _ g).trans (store_same _ _ _)
  have w : b₁.2.2 b₀.1 = (line z (pivot z)).2 :=
    (q.rows _ g).trans (store_same _ _ _)
  change κ.Known _ _ _ _ _ _ _ _ _
  refine ⟨l,?_,?_,?_,?_,?_⟩
  · intro i
    rw [Archive.zone,f]
    exact m.mask _
  · rw [f]
    change ((z.2.2 (pivot z)).1:ℤ) = _
    rw [m.chosen,m.length]
  · rw [f]
    change z.2.1 (pivot z) - ((z.2.2 (pivot z)).1:ℤ) = _
    rw [m.chosen,m.length,m.price j (m.here m.fixed),m.stretch j m.fixed]
    simp [Wedge.stretch]
  · rw [f]
    exact m.chosen
  · funext i
    change rectangle b₁.1 n b₁.2.2 b₀.1 i.val = _
    rw [rectangle_in _ l i.isLt,w,m.column_at]

end NR53.Phys.Reader.Collect
