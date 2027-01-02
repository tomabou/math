import NR53.GroveRun
import NR53.ContactClass

/-! Earliest common support in postorder, allowing repeated masks. A synthetic last slot represents the outer form. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Nested.Grove
open Finset Contacts PartialMove
variable {w : Grove} {i j k a b c r u v : ℕ}
  {F : Type} [Field F] [DecidableEq F] {z : Batch.Input F}
  {q : Mask} {p : Mem ℕ} {D : Grid F}

section

def covers (w : Grove) (k i : ℕ) :=
  k = w.count ∨ (k < w.count ∧ i ∈ w.area k)

structure First (w : Grove) (k i j : ℕ) : Prop where
  left : w.covers k i
  right : w.covers k j
  before : ∀ a < k, i ∈ w.area a → j ∉ w.area a

namespace First
variable (e : w.First k i j)
include e

theorem bound : k ≤ w.count := e.left.elim Eq.le (fun h => h.1.le)

theorem minimal (a : w.covers c i) (b : w.covers c j) : k ≤ c := by
  rcases a with rfl|a
  · exact e.bound
  rcases b with h|b
  · exact (a.1.ne h).elim
  exact le_of_not_gt (fun h => e.before _ h a.2 b.2)

theorem light (g : w.Sound) (y : k < w.count) :
    (∀ a < k, w.level a = w.level k → i ∉ w.area a) ∨
    (∀ a < k, w.level a = w.level k → j ∉ w.area a) := by
  by_contra! q
  obtain ⟨⟨a,l,d,m⟩,b,r,v,n⟩ := q
  have f := (e.left.resolve_left y.ne).2
  have h := (e.right.resolve_left y.ne).2
  have u := g.up l.le y m f
  have t := g.up r.le y n h
  have z : Disjoint (w.area a) (w.area b) := by
    rcases le_total a b with q|q
    · exact (g.ordered _ _ q (r.trans y)).resolve_left (fun o => e.before _ r (o m) n)
    exact ((g.ordered _ _ q (l.trans y)).resolve_left (fun o => e.before _ l m (o n))).symm
  have b₁ := Contacts.half (S:=w.area) (x:=k) m d.symm
  have b₂ := Contacts.half (S:=w.area) (x:=k) n v.symm
  have b₃ := card_le_card (union_subset u t)
  rw [card_union_of_disjoint z] at b₃
  omega

end First

theorem exists_first (w : Grove) (i j : ℕ) : ∃ k, w.First k i j := by
  classical
  have m : ∃ k, w.covers k i ∧ w.covers k j := ⟨w.count,.inl rfl,.inl rfl⟩
  obtain ⟨a,b⟩ := Nat.find_spec m
  refine ⟨_,a,b,fun t v l u => ?_⟩
  have g : Nat.find m ≤ w.count := Nat.find_min' m ⟨.inl rfl,.inl rfl⟩
  exact Nat.find_min m v ⟨.inr ⟨v.trans_le g,l⟩,.inr ⟨v.trans_le g,u⟩⟩

end

/-! The maximum of the two read times equals the earliest common slot, including the synthetic outer slot. -/
section

structure Ranks (z : Batch.Input F) (w : Grove) : Prop where
  book : w.Sound
  limit : w.count < Batch.n z
  stamp : ∀ k ≤ w.count, Batch.tags z k < Batch.layers z
  equal : ∀ a < w.count, ∀ k ≤ w.count, Batch.tags z a = Batch.tags z k →
    k < w.count ∧ w.level a = w.level k

def ListsAxis (w : Grove) (q : Mask) (r i : ℕ) :=
  ∀ a < w.count + 1, q a r = true ↔ w.covers a i

def atTime (z : Batch.Input F) (b : ℕ) (q : Mask) (r : ℕ) :=
  firstRead (Batch.n z) b (Batch.tags z) q r

namespace Ranks
variable (g : Ranks z w)
include g

theorem low (h : w.ListsAxis q r i) (y : w.covers k i) :
    atTime z (Batch.tags z k) q r ≤ k := by
  have d := y.elim Eq.le (fun t => t.1.le)
  let f := fun a => if decide (Batch.tags z a = Batch.tags z k) && q a r then a else Batch.n z
  have e := ((least_iff (Batch.n z) (Batch.n z) f _).mp le_rfl).2 k (d.trans_lt g.limit)
  change leastTime (Batch.n z) (Batch.n z) f ≤ _
  rwa [show f k = k by simp [f,(h _ (Nat.lt_succ_of_le d)).mpr y]] at e

theorem high (h : w.ListsAxis q r i) (u : k ≤ w.count)
    (v : k < w.count → ∀ a < k, w.level a = w.level k → i ∉ w.area a) :
    k ≤ atTime z (Batch.tags z k) q r := by
  apply (least_iff _ _ _ _).mpr
  refine ⟨u.trans g.limit.le,fun a l => ?_⟩
  by_cases d : a < k
  · have t := d.trans_le u
    split
    next b =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at b
      have a₀ := g.equal _ t _ u b.1
      exact False.elim (v a₀.1 a d a₀.2 (((h _ (by omega)).mp b.2).resolve_left t.ne).2)
    · exact u.trans g.limit.le
  split <;> omega

theorem exact_time (l : w.ListsAxis (Batch.rows z) r i)
    (h : w.ListsAxis (Batch.cols z) c j) (b : w.First k i j) :
    max (atTime z (Batch.tags z k) (Batch.rows z) r)
      (atTime z (Batch.tags z k) (Batch.cols z) c) = k := by
  refine le_antisymm (max_le (g.low l b.left) (g.low h b.right)) ?_
  by_cases w₀ : k < w.count
  · rcases b.light g.book w₀ with t|t
    · exact (g.high l b.bound (fun _ => t)).trans (le_max_left _ _)
    exact (g.high h b.bound (fun _ => t)).trans (le_max_right _ _)
  exact (g.high l b.bound (fun t => False.elim (w₀ t))).trans (le_max_left _ _)

end Ranks

end

/-! Precompute the two clocks for each size class and then find the first joint read with a logarithmic scan per pair. -/
section

abbrev Clocks := Mem (Mem ℕ × Mem ℕ)
def clocks (z : Batch.Input F) : Clocks :=
  tab (fun _ => 0,fun _ => 0) (Batch.layers z) fun b => (Batch.row z b,Batch.col z b)

def laterAt (p : Clocks) (i j b : ℕ) := max ((p b).1 i) ((p b).2 j)

def trial (z : Batch.Input F) (p : Clocks) (i j b : ℕ) :=
  let k := laterAt p i j b
  if Batch.rows z k i && Batch.cols z k j then k else Batch.n z

def meetAt (z : Batch.Input F) (p : Clocks) (l i j : ℕ) :=
  leastTime (Batch.n z) l (trial z p i j)

theorem later_clock (y : r < Batch.n z) (u : c < Batch.t z) (d : b < Batch.layers z) :
    laterAt (clocks z) r c b =
      max (atTime z b (Batch.rows z) r) (atTime z b (Batch.cols z) c) := by
  simp only [laterAt,clocks,tab_in _ _ d,Batch.row,Batch.col,Batch.request,tab_in _ _ y,
    tab_in _ _ u,atTime]

namespace Ranks
variable (g : Ranks z w) (y : r < Batch.n z) (u₀ : c < Batch.t z)
  (l : w.ListsAxis (Batch.rows z) r i)
  (h : w.ListsAxis (Batch.cols z) c j) (b₀ : w.First k i j)
include g y u₀ l h b₀

theorem meet_slot :
    meetAt z (clocks z) (Batch.layers z) r c = k := by
  have d := g.stamp _ b₀.bound
  have x : trial z (clocks z) r c (Batch.tags z k) = k := by
    rw [trial]
    simp only [later_clock y u₀ d,g.exact_time l h b₀,
      (l _ (Nat.lt_succ_of_le b₀.bound)).mpr b₀.left,
      (h _ (Nat.lt_succ_of_le b₀.bound)).mpr b₀.right,Bool.and_true,↓reduceIte]
  apply le_antisymm
  · exact (((least_iff (Batch.n z) (Batch.layers z) (trial z (clocks z) r c) _).mp
      le_rfl).2 _ d).trans_eq x
  · apply (least_iff _ _ _ _).mpr
    refine ⟨b₀.bound.trans g.limit.le,?_⟩
    intro a _
    simp only [trial]
    split
    next e =>
      rw [Bool.and_eq_true] at e
      by_contra! f
      have d := Nat.lt_succ_of_le (f.trans_le b₀.bound).le
      exact (b₀.minimal ((l _ d).mp e.1) ((h _ d).mp e.2)).not_gt f
    exact b₀.bound.trans g.limit.le

theorem entry (v : Batch.Ready z) :
    Batch.solve z (Batch.tags z k) r c = execute z.2.1 z.2.2.1 k r c := by
  rw [Batch.solve,tab_in _ _ (g.stamp _ b₀.bound)]
  exact Batch.at_layer v _ y u₀ (b₀.bound.trans g.limit.le) (g.exact_time l h b₀)

end Ranks

end

/-! The clocks are tabulated once. Both scans for each size class are included in the same rectangular budget. -/
section
open Elim
variable {ι : Type*} {s : ℝ} {zz : ι → Batch.Input F}
  {Z : ι → ℕ} {T : ι → ℝ}

abbrev Page (F : Type) := Batch.Input F × Clocks × ℕ × Mem (Grid F)
def page (z : Batch.Input F) : Page F := (z,clocks z,Batch.layers z,Batch.solve z)

theorem pay_tick {X : Type} {x : ι → X} {b : ι → ℕ}
    (h : Dense F s (Batch.n ∘ zz) (Batch.t ∘ zz))
    (hz : Paid F x zz (Batch.cost s zz)) (hb : Paid F x b (Batch.cost s zz)) :
    Paid F x (fun i => (Batch.row (zz i) (b i),Batch.col (zz i) (b i))) (Batch.cost s zz) := by
  have a := hz.snd.snd.snd.snd
  exact (Batch.paid_request h hz hb hz.fst.fst h.box a.fst).pair
    (Batch.paid_request h hz hb hz.fst.snd (fun _ => le_rfl) a.snd)

theorem pay_page (h : Dense F s (Batch.n ∘ zz) (Batch.t ∘ zz)) :
    Paid F zz (fun i => page (zz i)) (fun i => Batch.bound s (zz i)) := by
  let T := fun i => Batch.bound s (zz i)
  have e (i) : (Batch.layers (zz i):ℝ) ≤ T i :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (h.limit i)
  have v : Budget T := fun i => le_trans (by simp [Batch.layers]) (e i)
  have k := Fixed.var (F:=F) (X:=Batch.Input F)
  have q := (((Fixed.num 2).times k.fst.snd).asInt.paid zz v).seq
    (paid_log F (fun i => 2*Batch.t (zz i)) v (fun i => by
      refine le_trans ?_ (e i)
      simp [Batch.layers]))
  have u := q.thenFixed (Fixed.var.inc (.num 1)) v
  have a := Paid.input (F:=F) (a:=fun j : Tick (Batch.layers ∘ zz) => (zz j.1,j.2.val))
    (T:=fun j => Batch.cost s zz j.1)
  have b := pay_tick (s:=s) (zz:=fun j : Tick (Batch.layers ∘ zz) => zz j.1)
    ⟨h.prod,h.gt,fun j => h.pos j.1,fun j => h.box j.1⟩ a.fst a.snd
  have c : Paid F zz (fun i => clocks (zz i)) T :=
    Paid.tabulate (n:=Batch.layers ∘ zz) (f:=fun i k => (Batch.row (zz i) k,
      Batch.col (zz i) k)) v h.limit 1
      (fun _ => by simp only [Function.comp_apply,Nat.cast_one,one_mul]; exact le_rfl)
      u (((Fixed.num 0).empty.pair (Fixed.num 0).empty).paid zz v) b
  exact Paid.input.pair (c.pair (u.pair (Batch.paid h)))

/-! Write each matrix cell to one and only one postorder slot. All other slots keep zero at that pair of axes. -/
section
variable {x : Page F} {y : Mem (Grid F)} {a₀ : ℕ}

def tag (x : Page F) (i j : ℕ) := meetAt x.1 x.2.1 x.2.2.1 i j
def save (x : Page F) (i j k : ℕ) (y : Mem (Grid F)) :=
  store y k (store (y k) i (store (y k i) j (x.2.2.2 (Batch.tags x.1 k) i j)))

def deposit (x : Page F) (a : ℕ) (y : Mem (Grid F)) :=
  let i := a / Batch.t x.1
  let j := a % Batch.t x.1
  save x i j (tag x i j) y

def loop (x : Page F) := scan (fun _ _ _ => 0) (deposit x)
def distribute (z : Batch.Input F) :=
  loop (page z) (Batch.n z * Batch.t z)

theorem deposit_view (e : j < Batch.t x.1) :
    deposit x a y k i j =
      if i * Batch.t x.1 + j = a ∧ k = tag x i j then
        x.2.2.2 (Batch.tags x.1 k) i j else y k i j := by
  let t := Batch.t x.1
  have b : i*t+j = a ↔ i = a/t ∧ j = a%t := by
    constructor
    · rintro rfl
      rw [Nat.mul_comm i t,Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < t),
        Nat.div_eq_of_lt e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e,zero_add]
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact Nat.div_add_mod' _ _
  change save x (a/t) (a%t) (tag x (a/t) (a%t)) y _ _ _ =
    if i*t+j = a ∧ _ then _ else _
  simp only [b,save]
  by_cases hi : i = a/t
  · subst i
    by_cases hj : j = a%t
    · subst j
      by_cases hk : k = tag x (a/t) (a%t) <;> simp [store,hk]
    · by_cases hk : k = tag x (a/t) (a%t) <;> simp [store,hj,hk]
  · by_cases hk : k = tag x (a/t) (a%t) <;> simp [store,hi,hk]

theorem loop_at (e : j < Batch.t x.1) (m : ℕ) :
    loop x m k i j =
      if i*Batch.t x.1+j < m ∧ k = tag x i j then
        x.2.2.2 (Batch.tags x.1 k) i j else 0 := by
  induction m with
  | zero => simp [loop,scan]
  | succ m ih =>
    change deposit x m (loop x m) k i j = _
    rw [deposit_view e,ih]
    split_ifs <;> first | rfl | omega

end

/-! Correctness at the earliest common postorder slot, including a synthetic root. -/
namespace Ranks
variable (g : Ranks z w) (f : Batch.Ready z) (y : r < Batch.n z) (u₀ : c < Batch.t z)
  (l : w.ListsAxis (Batch.rows z) r i)
  (h : w.ListsAxis (Batch.cols z) c j) (b₀ : w.First k i j)

include g f y u₀ l h b₀

theorem read_at (a : ℕ) :
    distribute z a r c = if a = k then execute z.2.1 z.2.2.1 k r c else 0 := by
  have d : r*Batch.t z+c < Batch.n z * Batch.t z := calc
    _ < r*Batch.t z + Batch.t z := Nat.add_lt_add_left u₀ _
    _ = (r+1)*Batch.t z := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ y
  rw [distribute,loop_at (x:=page z) u₀]
  simp only [page,tag,d,true_and,g.meet_slot y u₀ l h b₀]
  split
  next e =>
    subst a
    exact g.entry y u₀ l h b₀ f
  rfl

end Ranks

end

end NR53.Nested.Grove
