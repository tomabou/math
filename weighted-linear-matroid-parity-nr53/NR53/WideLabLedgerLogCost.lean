import NR53.WideLabLedgerIndexCost
import NR53.ShrinkData

/-! Primitive instruction derivations for the two scalar recurrences. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids} {flags : Mem Bool}
  {Y X : Type} {J : Type*} {T : J → ℝ}
variable {d : Patch F} {z : Palette} {y : Leaf F} {p₀ : Mem ℤ}

section
variable {f : X → Patch F} {g : X → Leaf F} {k h : X → ℕ}

theorem fixed_mark (c : Fixed F g) (w : Fixed F k) :
    Fixed F (fun i => mark (g i) (k i)) := by
  let z := c.fst.fst.snd.fst
  exact (c.fst.snd.get w).branch z ((z.fst.inc (.num 1)).pair (z.snd.put z.fst w))

theorem fixed_line (c : Fixed F g) (w : Fixed F k) (e : Fixed F h) :
    Fixed F (fun i => line (g i) (k i) (h i)) :=
  (c.fst.snd.get e).branch ((c.fst.fst.snd.snd.get e).get w)
    ((e.eq w).by_test (.lit 1) (.lit 0))

theorem fixed_data (c : Fixed F f) (w : Fixed F k) (e : Fixed F h) :
    Fixed F (fun i => (f i).data (k i) (h i)) :=
  Flip.fixed_cell c.snd.snd.snd (c.snd.snd.fst.get w) (c.snd.snd.fst.get e)

theorem fixed_foot (c : Fixed F f) (w : Fixed F k) :
    Fixed F (fun i => (f i).foot (k i)) := fixed_data c c.snd.fst w

theorem fixed_oldZ (c : Fixed F f) (w : Fixed F k) (e : Fixed F h) :
    Fixed F (fun i => (f i).oldZ (k i) (h i)) :=
  Flip.fixed_cell ((Fixed.num 0).pair (c.fst.snd.fst.pair c.fst.fst.snd)) w e

theorem fixed_loose (c : Fixed F f) (w : Fixed F k) (e : Fixed F h) :
    Fixed F (fun i => (f i).loose (k i) (h i)) :=
  (w.eq c.snd.fst).by_test (.lit 0) ((e.eq c.snd.fst).by_test (.lit 0) (fixed_data c w e))

theorem fixed_entry (c : Fixed F f) (w : Fixed F k) (e : Fixed F h) :
    Fixed F (fun i => (f i).entry (k i) (h i)) :=
  (((fixed_oldZ c w e).add (fixed_loose c w e)).sub ((fixed_foot c w).mul
    (fixed_oldZ c c.snd.fst e))).sub ((fixed_oldZ c w c.snd.fst).mul (fixed_foot c e))

theorem fixed_delta (c : Fixed F f) (w : Fixed F k) (e : Fixed F h) :
    Fixed F (fun i => (f i).delta (k i) (h i)) :=
  (((c.fst.fst.fst.fst.snd.snd.get e).get w).sub ((e.eq w).by_test (.lit 1) (.lit 0))).mul
    (fixed_foot c e)

theorem fixed_group (c : Fixed F f) :
    Fixed F (fun i => (f i).group) := c.fst.fst.fst.fst.fst.fst

theorem fixed_keys (c : Fixed F f) :
    Fixed F (fun i => (f i).keys) := c.fst.fst.fst.fst.snd.fst

end

/-! The two factors are computed by one uniform program with linear work in the local number of axes times the width of the sparse rows. -/
def labor (d : Patch F) : ℝ :=
  ((d.group.1:ℝ)+1)*((d.keys.1:ℝ)+d.colors.2.1+1)

theorem one (d : Patch F) : 1 ≤ labor d :=
  one_le_mul_of_one_le_of_one_le (by simp) (le_add_of_nonneg_left (by positivity))

theorem paid_row (w : J → Patch F) :
    Paid F w (fun i => (w i).row) (fun i => labor (w i)) := by
  let U := fun i => ((w i).keys.1:ℝ)+1
  let z := Fixed.var (F:=F) (X:=Patch F)
  have c := fixed_group z
  refine pay_uniform (v:=Patch.extend) (fun _ => one _) c (.lit 0)
    (show Budget U from fun _ => by simp [U]) ?_ ?_
  · intro i
    unfold U labor
    gcongr <;> linarith
  let r := Fixed.var (F:=F) (X:=Patch F × ℕ)
  let a := Fixed.var (F:=F) (X:=(Patch F × ℕ) × ℕ)
  let y := fun j : Tick (fun i => (w i).group.1) =>
    (w j.1,(w j.1).group.2 j.2.val)
  have v : Budget (fun j : Tick (fun i => (w i).group.1) => U j.1) :=
    fun j => by simp [U]
  have u := SparseMap.paid_sum (fixed_keys r.fst).fst
    (fixed_delta a.fst.fst a.fst.snd ((fixed_keys a.fst.fst).snd.get a.snd)) y v
    (fun _ => le_add_of_nonneg_right zero_le_one)
  let f := Fixed.var (F:=F) (X:=F × F)
  let add := f.fst.add f.snd
  have h := (((fixed_foot r.fst r.snd).paid y v).pair u).thenFixed add v
  exact (((fixed_line r.fst.fst.fst r.snd r.fst.snd.fst).paid y v).pair h).thenFixed add v

theorem paid_rectangle (w : J → Patch F) :
    Paid F w (fun i => (w i).rectangle) (fun i => labor (w i)) := by
  let U := fun i => ((w i).group.1:ℝ)+1
  let z := Fixed.var (F:=F) (X:=Patch F)
  refine pay_uniform (v:=Patch.stripe) (fun _ => one _) z.fst.snd.snd (Fixed.lit 0).empty
    (show Budget U from fun _ => by simp [U]) ?_ ?_
  · intro i
    unfold U labor
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)) (by positivity)
  let r := Fixed.var (F:=F) (X:=Patch F × ℕ)
  let a := Fixed.var (F:=F) (X:=(Patch F × ℕ) × ℕ)
  exact pay_index (fixed_group r.fst) (.lit 0) (fixed_entry a.fst.fst a.fst.snd a.snd)
    _ (fun _ => by simp [U]) (fun _ => le_add_of_nonneg_right zero_le_one)

theorem paid_next (w : J → Patch F) :
    Paid F w (fun i => (w i).next) (fun i => labor (w i)) := by
  let v := Fixed.var (F:=F) (X:=Patch F × Mem F)
  have c : Budget (fun i => labor (w i)) := fun _ => one _
  let y := v.fst.fst.fst
  let a := v.fst.snd.fst
  let m := y.fst.fst.fst.pair ((fixed_mark y a).pair (y.fst.fst.snd.snd.put a v.snd))
  exact ((Paid.input.pair (paid_row w)).thenFixed
    (m.pair (y.fst.snd.put a (.bit true))) c).pair (paid_rectangle w)

/-! Track both directions of the address translation from the current axis order to the period entrance. -/
section
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}

abbrev Links := ℕ × Mem ℕ × Mem ℕ

def identity (n : ℕ) : Links := (n,tab 0 n id,tab 0 n id)

def shrink (q : Links) (α : Addresses) : Links :=
  (q.1,tab 0 α.1.1 (fun i => q.2.1 (α.2.1 i)),tab 0 q.1 (fun i => α.2.2 (q.2.2 i)))

structure Carries (q : Links) (e : Fin m ↪ Fin n) : Prop where
  size : q.1 = n
  label : ∀ i, q.2.1 i.val = (e i).val
  pos : ∀ i, q.2.2 (e i).val = i.val

theorem carries_id (n : ℕ) : Carries (identity n) (Function.Embedding.refl (Fin n)) :=
  ⟨rfl,fun i => tab_in _ _ i.isLt,fun i => tab_in _ _ i.isLt⟩

theorem Carries.shrink {q : Links} (g : Carries q e) (v : Assign α f σ) :
    Carries (shrink q α) (f.trans e) := by
  refine ⟨g.size,?_,?_⟩
  · intro i
    simp only [Ledger.shrink,tab_in _ _ (i.isLt.trans_eq v.size.symm),v.label,g.label]
    rfl
  intro i
  change tab 0 q.1 (fun j => α.2.2 (q.2.2 j)) (e (f i)).val = _
  rw [tab_in _ _ ((e (f i)).isLt.trans_eq g.size.symm),g.pos,v.pos]

theorem paid_shrink (w : J → Links × Addresses) (h : Budget T)
    (n : ∀ i, ((w i).1.1:ℝ) ≤ T i) (m : ∀ i, ((w i).2.1.1:ℝ) ≤ T i) :
    Paid F w (fun i => shrink (w i).1 (w i).2) T := by
  let v := Fixed.var (F:=F) (X:=Links × Addresses)
  let p := Fixed.var (F:=F) (X:=(Links × Addresses) × ℕ)
  have a := p.fst.fst.snd.fst.get (p.fst.snd.snd.fst.get p.snd)
  have b := p.fst.snd.snd.snd.get (p.fst.fst.snd.snd.get p.snd)
  exact Paid.input.fst.fst.pair
    ((v.snd.fst.fst.payTab (.num 0) a w h m).pair (v.fst.fst.payTab (.num 0) b w h n))

/-! A single table indexed by the entry pivots survives all changes of numbering. -/
section

abbrev Log (F : Type) := Links × Palette × Ids × Mem (Leaf F)
abbrev Order (F : Type) := (Log F × Addresses) × Mem ℕ × Flip.Board F

def empty (F : Type) [Field F] := blank F (0,fun _ => 0) (fun _ => 0)

namespace Log
variable (v : Log F)

def route := v.1
def pigment := v.2.1
def list := v.2.2.1
def leaf := v.2.2.2

end Log

namespace Order
variable (o : Order F)

def prior := o.1.1
def after := shrink o.prior.route o.1.2
def pin (j : ℕ) := o.prior.route.2.1 (o.2.1 (o.prior.route.2.2 j))

def atLeaf (j : ℕ) : Patch F :=
  ((o.prior.leaf j,o.prior.pigment),o.pin j,o.prior.route.2.2,o.2.2)

def records := index o.prior.list (empty F) (fun j => (o.atLeaf j).next)

def run : Log F := (o.after,o.prior.pigment,o.prior.list,o.records)

def work :=
  ∑ j ∈ range o.prior.list.1, labor (o.atLeaf (o.prior.list.2 j))

end Order

theorem fixed_blank {a : X → Ids} {p : X → Mem ℤ}
    (h : Fixed F a) (v : Fixed F p) :
    Fixed F (fun x => blank F (a x) (p x)) := by
  let k := (Fixed.num (F:=F) (X:=X) 0).pair (Fixed.num 0).empty
  let u := (Fixed.lit (F:=F) (X:=X) (0:F)).empty.empty
  exact (((h.pair v).pair (k.pair u)).pair (Fixed.bit false).empty).pair u

theorem fixed_empty : Fixed F (fun _ : X => empty F) :=
  fixed_blank ((Fixed.num 0).pair (Fixed.num 0).empty) (Fixed.int 0).empty

end

/-! The program pays for the sum of local update costs, and for one reindexing of the two address arrays. -/
section
variable {o : Order F} {v : Log F} {w : J → Order F}

theorem fixed_atLeaf :
    Fixed F (fun v : Order F × ℕ => v.1.atLeaf v.2) := by
  let x := Fixed.var (F:=F) (X:=Order F × ℕ)
  let q := x.fst.fst.fst
  let b := q.fst.snd.fst.get (x.fst.snd.fst.get (q.fst.snd.snd.get x.snd))
  exact ((q.snd.snd.snd.get x.snd).pair q.snd.fst).pair
    (b.pair (q.fst.snd.snd.pair x.fst.snd.snd))

theorem paid_records (w : J → Order F) (h : Budget T)
    (u : ∀ i, (w i).work ≤ T i) :
    Paid F w (fun i => (w i).records) T := by
  let x := Fixed.var (F:=F) (X:=Order F)
  refine pay_steps (U:=fun i j => labor ((w i).atLeaf j)) (v:=fun o j => (o.atLeaf j).next)
    h x.fst.fst.snd.snd.fst fixed_empty (fun _ _ _ => one _) u ?_
  exact (fixed_atLeaf.paid _ (fun _ => one _)).seq (paid_next _)

theorem paid_run (w : J → Order F) (h : Budget T)
    (n : ∀ i, ((w i).prior.route.1:ℝ) ≤ T i)
    (m : ∀ i, ((w i).1.2.1.1:ℝ) ≤ T i)
    (u : ∀ i, (w i).work ≤ T i) :
    Paid F w (fun i => (w i).run) T := by
  have a := Paid.input (F:=F) (a:=w) (T:=T)
  have b := a.fst.fst.snd
  exact ((a.fst.fst.fst.pair a.fst.snd).seq (paid_shrink _ h n m)).pair
    (b.fst.pair (b.snd.fst.pair (paid_records w h u)))

/-! The fixed data of each hidden cell are independent of which singleton and auxiliary axes still survive. -/
section
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}

structure Base (V : Type) (n : ℕ) where
  axis : V → Fin n
  area : V → Set (Fin n)
  price : V → Fin n → ℤ
  side : Fin n → ℤ
  mem : ∀ g, axis g ∈ area g
  apart : ∀ i j, i ≠ j → Disjoint (area i) (area j)

structure Act (F : Type) [Field F] (n : ℕ) where
  pin : Fin n
  touched : Set (Fin n)
  map : (Fin n → F) ≃ₗ[F] (Fin n → F)
  form : Form F (Fin n → F)
  tight : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

def init (F : Type) [Field F] (a : Fin n) : Act F n :=
  ⟨a,∅,.refl _ _,emptyForm F _,.refl _ _⟩

def Act.op (d : Act F n) (a : Fin n) := bundle a d.pin d.map d.form

def Act.replace (d : Act F n) (p : Fin n → ℤ) (a b : Fin n) (H : Form F (Fin n → F)) :
    Act F n :=
  ⟨b,insert b d.touched,d.map.trans (column b H),update b H d.form,
    (d.tight.trans (toggle F (Upper.turn d.pin b))).trans (pairing (exactForm (edge a b p) H))⟩

def Base.legal (d : Base V n) (g : V) (u : Act F n) :=
  Compact (d.area g) u.touched (d.price g) d.side (d.axis g) u.pin u.map u.form u.tight

structure Stored (v : Log F) (e : Fin m ↪ Fin n) (B : Base V n)
    (D : V → Act F n) (k : ℕ) : Prop where
  link : Carries v.route e
  roots : Names v.list (fun g => (B.axis g).val)
  sign : ∀ g, Tones v.pigment (B.area g) (switch (B.axis g) B.side)
  localData : ∀ g, let d := D g
    Shows (v.leaf (B.axis g).val) v.pigment (B.area g) d.touched
      (switch (B.axis g) (B.price g)) d.map d.form
  span : ∀ g, (v.leaf (B.axis g).val).1.1.width ≤ k
  cap : v.pigment.2.1 ≤ k

theorem Base.injective (b : Base V n) : Function.Injective b.axis := by
  intro i j e
  by_contra h
  exact Set.disjoint_left.mp (b.apart i j h) (b.mem i) (e.symm ▸ b.mem j)

theorem Base.eq (b : Base V n) {g h : V} (v : i ∈ b.area g) (w : i ∈ b.area h) : g = h := by
  by_contra d
  exact Set.disjoint_left.mp (b.apart g h d) v w

theorem Base.bound (b : Base V n) : Fintype.card V ≤ n := by
  simpa using Fintype.card_le_of_injective b.axis b.injective

theorem Base.mass (b : Base V n) : ∑ g, Fintype.card (↥(b.area g)) ≤ n := by
  let idx := fun x : Σ i, ↥(b.area i) => x.2.val
  have inj : Function.Injective idx := by
    rintro ⟨i,a,u⟩ ⟨j,c,t⟩ e
    change a = c at e
    subst c
    obtain rfl := b.eq u t
    rfl
  simpa [Fintype.card_sigma] using Fintype.card_le_of_injective idx inj

end

end

end

end Ledger

end NR53.Wedge.Spin.Deferred
