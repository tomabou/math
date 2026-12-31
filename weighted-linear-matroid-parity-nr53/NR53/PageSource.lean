import NR53.PageBound
import NR53.PageRates
import NR53.PagePad

/-! One walk simultaneously accumulates field entries and the index just after the last absent record. For a member present throughout the page the entry index may precede the page start. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}
open Phys.Bands
namespace Pages
variable {lit : Mem Bool} {d₀ : ℕ}
open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}

abbrev Book (F : Type) := Grid (ℕ × F)

def write (x : Job F) (k : ℕ) (a : Book F) : Book F :=
  store a (k+1) (tab (0,0) x.width fun i =>
    (if (x.flags k).2.2.2.2 i then (a k i).1 else k+1,(a k i).2 + x.1.2.2 k i))

def history (x : Job F) := scan (fun _ _ => (0,0)) (write x)
def sums (x : Job F) := history x x.count

theorem earlier (y : k ≤ l) : history x l k = history x k k := by
  induction l,y using Nat.le_induction with
  | base => rfl
  | succ l v ih =>
    rw [history,scan,write,store_other _ _ (Nat.ne_of_lt (Nat.lt_succ_of_le v))]
    exact ih

theorem at_next (y : k < x.count) (i : Fin x.width) :
    sums x (k+1) i.val = (if (x.flags k).2.2.2.2 i.val then (sums x k i.val).1 else k+1,
      (sums x k i.val).2 + x.1.2.2 k i.val) := by
  unfold sums
  rw [earlier (show k+1 ≤ x.count from y),earlier y.le]
  change write x k (history x k) (k+1) _ = _
  rw [write,store_same,tab_in _ _ i.isLt]

theorem seen_by (y : k ≤ x.count) (i : Fin x.width) : (sums x k i.val).1 ≤ k := by
  induction k with
  | zero =>
    rw [sums,earlier (Nat.zero_le _)]
    exact le_refl _
  | succ k ih =>
    rw [at_next y]
    dsimp only
    split
    · exact (ih (by omega)).trans (Nat.le_succ _)
    exact le_rfl

theorem absent_before (y : k < l) (v : l ≤ x.count) (i : Fin x.width) :
    (sums x l i.val).1 ≤ k ↔
      ∀ t, k ≤ t → t < l → (x.flags t).2.2.2.2 i.val = true := by
  induction l,y using Nat.le_induction with
  | base =>
    rw [at_next v]
    have h := seen_by (Nat.le_of_succ_le v) i
    dsimp only
    constructor
    · intro b t p q
      have : t = k := by omega
      subst t
      split at b
      · assumption
      · omega
    intro b
    rwa [ite_eq_left (b _ le_rfl (Nat.lt_succ_self _))]
  | succ l w ih =>
    rw [at_next v]
    have a := ih (Nat.le_of_succ_le v)
    dsimp only
    constructor
    · intro b t p q
      split at b
      next u =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ q) with rfl|s
        · exact u
        exact a.mp b _ p s
      omega
    intro b
    rw [ite_eq_left (b _ (by omega) (by omega))]
    exact a.mpr (fun t h e => b _ h (by omega))

/-! Read the common suffix of present axes at each interval end. The index of the last absence determines membership throughout a nested interval. -/
def packPages (n : ℕ) (a : Ids) (b : Book F) :=
  tab (0,fun _ => 0) a.1 fun j =>
    (a.2 j+1,tab 0 n fun i => (b (a.2 j+1) i).1)

def build (lit : Mem Bool) (x : Job F) : Plan :=
  (((stops lit x).1,x.width),x.changed,packPages x.width (stops lit x) (sums x))

theorem stop_eq (b : j < (stops lit x).1) :
    stop (build lit x) j = (stops lit x).2 j + 1 := by
  simp only [stop,build,packPages,tab_in _ _ b]

theorem start_eq (b : j ≤ (stops lit x).1) :
    start (build lit x) j = prior (stops lit x) j := by
  cases j with
  | zero => simp [start,prior]
  | succ j =>
    rw [succ,prior_succ]
    exact stop_eq b

theorem enter_eq (b : j < (stops lit x).1) (i : Fin x.width) :
    enter (build lit x) j i.val = (sums x ((stops lit x).2 j + 1) i.val).1 := by
  simp only [enter,build,packPages,tab_in _ _ b,tab_in _ _ i.isLt]

theorem membership (g : Bands.Compact x.width lit x.1) (b : j < (stops lit x).1)
    (u : prior (stops lit x) j ≤ k) (q : k ≤ (stops lit x).2 j) (i : Fin x.width) :
    i ∈ Peel.zone x.width x.1 k ↔ enter (build lit x) j i.val ≤ k := by
  rw [enter_eq b,absent_before (Nat.lt_succ_of_le q) (valid_end b).1]
  exact ⟨fun a t v h => (one_page g b u v (Nat.le_of_lt_succ h)).1 a,fun a => a k le_rfl
    (Nat.lt_succ_of_le q)⟩

theorem on_row (g : Bands.Compact x.width lit x.1) (b : j < (stops lit x).1)
    (i : Fin x.width) (r : lit i.val = true) (u : enter (build lit x) j i.val < stop (build lit x) j) :
    enter (build lit x) j i.val ≤ start (build lit x) j := by
  rw [stop_eq b] at u
  rw [start_eq b.le]
  have y := before_end b
  have h := (membership g b y le_rfl i).mpr (Nat.le_of_lt_succ u)
  have e := congrArg Prod.fst (constant b y le_rfl)
  apply (membership g b le_rfl y i).mp
  exact agree_rows e.symm i h r

/-! From an ordered normalized archive to a static outline, without supplying any endpoints or coordinates of the plan. -/
def sides (lit : Mem Bool) (x : Job F) := Branched.signs (Bands.colors x.width lit)

theorem sign_one (lit : Mem Bool) (x : Job F) (i : Fin x.width) :
    sides lit x i = 1 ↔ lit i.val = true := by
  cases t : lit i.val <;> simp [sides,Branched.signs,Bands.colors,t]

theorem outline (g : Bands.Compact x.width lit x.1) :
    Outline x (Equiv.refl _) (sides lit x) (build lit x) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j b
    change j < (stops lit x).1 at b
    rw [start_eq b.le,stop_eq b]
    exact Nat.lt_succ_of_le (before_end b)
  · exact (start_eq le_rfl).trans (last_end lit x)
  · intro j b k v q i
    change j < (stops lit x).1 at b
    rw [stop_eq b] at q
    rw [start_eq b.le] at v
    exact membership g b v (Nat.le_of_lt_succ q) i
  · intro j b i r
    exact on_row g b i ((sign_one _ _ _).mp r)
  · intro j b _
    change j < (stops lit x).1 at b
    rw [start_eq b.le]
    obtain ⟨i,w,r⟩ := (g.live ((before_end b).trans_lt (valid_end b).1)).2
    exact ⟨i,(sign_one _ _ _).mpr r,w⟩
  · intro j b k _ y
    change j < (stops lit x).1 at b
    rw [stop_eq b] at y
    exact (g.live ((Nat.lt_of_succ_lt_succ y).trans (valid_end b).1)).1
  · intro j b k v q
    change j < (stops lit x).1 at b
    rw [stop_eq b] at q
    rw [start_eq b.le] at v ⊢
    exact (one_page g b le_rfl v (Nat.le_of_lt_succ q)).2.symm

/-! The actual three scalar accessors. At the right boundary the timestamp is the final record's base price plus its duration. -/
abbrev Directory (F : Type) := Ids × Mem Replace.Directive × Book F × Grid ℤ

def readTime (d : Directory F) (j k : ℕ) :=
  let b := d.1.2 j
  if decide (k = b+1) then (d.2.1 b).2.2.1 + (d.2.1 b).2.2.2.1 else (d.2.1 k).2.2.1

def access (F : Type) [Field F] : Access F (Directory F) :=
  ⟨fun v => v.2.2.2,fun v => (v.1.2.1 (v.1.1.2 v.2)).1,
   fun v => readTime v.1.1 v.1.2 v.2,
   fun v => (v.1.1.1.2.2.1 v.2 v.1.2).2⟩

def storage (lit : Mem Bool) (x : Job F) : Directory F :=
  (stops lit x,x.flags,sums x,x.bids)

def prepare (lit : Mem Bool) (x : Job F) : DataSet F (Directory F) :=
  ((build lit x,storage lit x),x.price,x.rows)

theorem elementary (F : Type) [Field F] [DecidableEq F] : Elementary (access F) := by
  have y := Fixed.var (F:=F) (X:=Directory F × ℕ)
  have z := Fixed.var (F:=F) (X:=(Directory F × ℕ) × ℕ)
  have u := Fixed.var (F:=F) (X:=((Directory F × ℕ) × ℕ) × ℕ)
  have l := z.fst.fst.fst.snd.get z.fst.snd
  have r := z.fst.fst.snd.fst
  have a := (r.get l).snd.snd
  exact ⟨(Fixed.var (F:=F) (X:=Directory F)).snd.snd.snd,(y.fst.snd.fst.get (y.fst.fst.snd.get y.snd)).fst,
    (z.snd.eq (l.inc (Fixed.num 1))).branch (a.fst.plus a.snd.fst)
      (r.get z.snd).snd.snd.fst,((u.fst.fst.fst.snd.snd.fst.get u.snd).get u.fst.snd).snd⟩

theorem fee (_b : j < (stops lit x).1) (w : k ≤ (stops lit x).2 j) :
    readTime (storage lit x) j k = (x.flags k).2.2.1 := by
  simp [readTime,storage,show k ≠ (stops lit x).2 j+1 by omega]

theorem duration {U : List (Fin x.width)}
    (a : Branched.Restart.Licensed x (Equiv.refl _) (sides lit x) U)
    (g : Bands.Compact x.width lit x.1) (b : j < (stops lit x).1)
    (v : prior (stops lit x) j ≤ k) (w : k ≤ (stops lit x).2 j) :
    readTime (storage lit x) j (k+1) - readTime (storage lit x) j k = (x.flags k).2.2.2.1 := by
  rw [fee b w]
  rcases w.eq_or_lt with rfl|w
  · simp [readTime,storage]
  rw [fee b w]
  obtain ⟨_,α,_,_,_,_,_,_,t,_⟩ := a
  have z : k+1 < 0+α.nodes := by
    rw [Nat.zero_add,← t.length]
    exact Nat.lt_of_le_of_lt w (valid_end b).1
  rw [sub_eq_iff_eq_add,add_comm]
  exact t.tape.same_rate (Nat.zero_le _) z (one_page g b v (Nat.le_succ _) w).2

/-! The old ordered packet alone determines all cut points, times, prefix values and masks required by the split solver. -/
section
variable {U : List (Fin x.width)} {δ : ℝ}

structure ValidInput (lit : Mem Bool) (x : Job F) (U : List (Fin x.width)) : Prop where
  licensed : Branched.Restart.Licensed x (Equiv.refl _) (sides lit x) U
  compact : Bands.Compact x.width lit x.1
  padded : Peel.Padded x.width x.1

theorem ValidInput.source (w : ValidInput lit x U) :
    Source (access F) x (Equiv.refl _) (sides lit x) (prepare lit x) := by
  have g := w.compact
  refine ⟨outline g,rfl,rfl,w.padded,?_,?_,?_,?_⟩
  · intro j b
    change j < (stops lit x).1 at b
    change (x.flags ((stops lit x).2 j)).1 = (x.flags (start (build lit x) j)).1
    rw [start_eq b.le]
    exact (one_page g b le_rfl (before_end b) le_rfl).2.symm
  · intro j b k _ r
    change j < (stops lit x).1 at b
    change k < stop (build lit x) j at r
    rw [stop_eq b] at r
    exact fee b (Nat.le_of_lt_succ r)
  · intro j b k v r
    change j < (stops lit x).1 at b
    change k < stop (build lit x) j at r
    change start (build lit x) j ≤ k at v
    rw [stop_eq b] at r
    rw [start_eq b.le] at v
    exact duration w.licensed g b v (Nat.le_of_lt_succ r)
  intro j b k _ r i _
  change j < (stops lit x).1 at b
  change k < stop (build lit x) j at r
  rw [stop_eq b] at r
  have t := (Nat.le_of_lt_succ r).trans_lt (valid_end b).1
  change (sums x (k+1) i.val).2 - (sums x k i.val).2 =
    rectangle x.count x.width x.1.2.2 k i.val
  rw [at_next t,rectangle_in _ t i.isLt]
  exact add_sub_cancel_left _ _

def update (lit : Mem Bool) (x : Job F) := (access F).compute (prepare lit x)

theorem ValidInput.result (w : ValidInput lit x U) :
    Done (access F) x (Equiv.refl _) (sides lit x) U (prepare lit x) (update lit x) ∧
    (update lit x).1.1 ≤ 4 * (rowSet x.width lit).card + 2 + U.length := by
  have a := Split.result w.source w.licensed
  exact ⟨a,a.bound.trans (Nat.add_le_add_right (stops_bound w.compact) _)⟩

end

end Pages

end NR53.Postorder.Split
