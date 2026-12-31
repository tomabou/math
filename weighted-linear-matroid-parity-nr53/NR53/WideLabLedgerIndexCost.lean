import NR53.WideLabUpperFace
import NR53.WideLabSparseStep
import NR53.FlipFixed
import NR53.Amortized

/-! Track the distinct pivot set of each cut with one append and one flag lookup. -/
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

def Listed (u : Ids) (S : Set (Fin n)) := Names u (fun a : ↥S => a.val.val)

theorem listed_iff : Listed u S ↔
    (∀ i < u.1, ∃ a ∈ S, a.val = u.2 i) ∧
    (∀ a ∈ S, ∃ i < u.1, u.2 i = a.val) ∧
    (∀ i < u.1, ∀ j < u.1, u.2 i = u.2 j → i = j) := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨fun i v => ⟨_,(e ⟨i,v⟩).property,h _⟩,?_,?_⟩
    · intro a b
      refine ⟨_,(e.symm ⟨a,b⟩).isLt,?_⟩
      simpa using (h (e.symm ⟨a,b⟩)).symm
    intro i v j w g
    exact congrArg Fin.val (e.injective (show e ⟨i,v⟩ = e ⟨j,w⟩ from
      Subtype.ext (Fin.ext ((h ⟨i,v⟩).trans (g.trans (h ⟨j,w⟩).symm)))))
  rintro ⟨c,d,k⟩
  have g (i : Fin u.1) : ∃ a : ↥S, a.val.val = u.2 i.val := by
    obtain ⟨j,h,w⟩ := c i.val i.isLt
    exact ⟨⟨j,h⟩,w⟩
  choose e w using g
  have f : Function.Injective e := fun i j h =>
    Fin.ext (k i.val i.isLt j.val j.isLt (by rw [← w,← w,h]))
  have o : Function.Surjective e := by
    intro a
    obtain ⟨i,v,l⟩ := d a.val a.property
    exact ⟨⟨i,v⟩,Subtype.ext (Fin.ext ((w _).trans l))⟩
  exact ⟨Equiv.ofBijective e ⟨f,o⟩,w⟩

theorem none_listed : Listed (0,fun _ => 0) (∅ : Set (Fin n)) := by simp [listed_iff]

theorem Listed.insert (h : Listed u S) (fresh : b ∉ S) :
    Listed (pushId b.val u) (insert b S) := by
  obtain ⟨d,k,r⟩ := listed_iff.mp h
  have e (i) (g : i < u.1) : b.val ≠ u.2 i := by
    obtain ⟨a,v,w⟩ := d i g
    exact fun x => fresh ((Fin.ext (x.trans w.symm)).symm ▸ v)
  rw [listed_iff]
  simp only [pushId]
  refine ⟨?_,?_,?_⟩
  · intro i v
    by_cases h : i = u.1
    · exact ⟨b,.inl rfl,by rw [h,store_same]⟩
    obtain ⟨a,j,w⟩ := d i (by omega)
    exact ⟨a,.inr j,w.trans (store_other _ _ h).symm⟩
  · rintro i (rfl|v)
    · exact ⟨u.1,by omega,store_same ..⟩
    obtain ⟨j,w,x⟩ := k i v
    exact ⟨j,by omega,(store_other _ _ w.ne).trans x⟩
  intro i v j w g
  unfold store at g
  split_ifs at g
  · omega
  · exact (e j (by omega) g).elim
  · exact (e i (by omega) g.symm).elim
  exact r i (by omega) j (by omega) g

/-! Write at the original axis labels. The scan length is local to the cut. -/
def steps (a : Ids) (x : Y) (v : ℕ → Y) :=
  scan (fun _ => x) (fun k t => store t (a.2 k) (v (a.2 k)))

def index (a : Ids) (x : Y) (v : ℕ → Y) := steps a x v a.1

theorem steps_at (a : Ids) (x : Y) (v : ℕ → Y) (k : ℕ) (j : ℕ)
    (p : ∃ i < k, a.2 i = j) : steps a x v k j = v j := by
  induction k with
  | zero => simp at p
  | succ k ih =>
    rw [steps,scan]
    by_cases b : j = a.2 k
    · rw [b,store_same]
    rw [store_other _ _ b]
    apply ih
    obtain ⟨i,g,e⟩ := p
    exact ⟨i,by have : i ≠ k := fun r => b ((r ▸ e : a.2 k = j).symm);omega,e⟩

theorem Listed.read (h : Listed u L) (x : Y) (v : ℕ → Y) (q : i ∈ L) :
    index u x v i.val = v i.val :=
  steps_at u x v _ _ ((listed_iff.mp h).2.1 _ q)

theorem pay_index {a : X → Ids} {x : X → Y} {v : X × ℕ → Y}
    (c : Fixed F a) (d : Fixed F x) (g : Fixed F v)
    (w : J → X) (q : Budget T) (h : ∀ i, ((a (w i)).1:ℝ) ≤ T i) :
    Paid F w (fun i => index (a (w i)) (x (w i)) (fun j => v (w i,j))) T := by
  let r := Fixed.var (F:=F) (X:=(X × ℕ) × Mem Y)
  have j := (r.fst.fst.seq c).snd.get r.fst.snd
  exact c.fst.payScan d.empty (r.snd.put j ((r.fst.fst.pair j).seq g)) w q h

/-! One cut. The stored transposed linear map has one row per distinct historical pivot. The two-form uses only rows of its fixed color. -/
section

abbrev Leaf (F : Type) := (SparseMap F × Mem Bool) × Grid F
abbrev Palette := Mem Bool × Ids
abbrev Patch (F : Type) := (Leaf F × Palette) × (ℕ × Mem ℕ × Flip.Board F)

def blank (F : Type) [Field F] (L : Ids) (p : Mem ℤ) : Leaf F :=
  (((((L,p),(0,fun _ => 0),fun _ _ => 0) : SparseMap F),fun _ => false),fun _ _ => 0)

def value (y : Leaf F) (r : Palette) (i j : ℕ) :=
  Flip.cell (0,r.1,y.2) i j

def line (y : Leaf F) (i j : ℕ) :=
  if y.1.2 j then y.1.1.body j i else if j=i then 1 else 0

def mark (y : Leaf F) (j : ℕ) :=
  if y.1.2 j then y.1.1.keys else pushId j y.1.1.keys

namespace Patch
variable (d : Patch F)

def old := d.1.1
def colors := d.1.2
def pivot := d.2.1
def group := d.old.1.1.group
def keys := d.old.1.1.keys
def data (i j : ℕ) := Flip.cell d.2.2.2 (d.2.2.1 i) (d.2.2.1 j)
def foot (i : ℕ) := d.data d.pivot i

def delta (i j : ℕ) :=
  (d.old.1.1.body j i - (if j = i then 1 else 0))*d.foot j

def extend (i : ℕ) :=
  line d.old i d.pivot + (d.foot i + ∑ k : Fin d.keys.1, d.delta i (d.keys.2 k.val))

def row := index d.group (0:F) d.extend

def oldZ (i j : ℕ) := value d.old d.colors i j

def loose (i j : ℕ) :=
  if i = d.pivot then 0 else if j = d.pivot then 0 else d.data i j

def entry (i j : ℕ) :=
  d.oldZ i j + d.loose i j - d.foot i * d.oldZ d.pivot j - d.oldZ i d.pivot * d.foot j

def stripe (i : ℕ) := index d.group (0:F) (d.entry i)
def rectangle := index d.colors.2 (fun _ => (0:F)) d.stripe

def tabulate : SparseMap F :=
  (d.old.1.1.1,mark d.old d.pivot,store d.old.1.1.body d.pivot d.row)

def next : Leaf F :=
  ((d.tabulate,store d.old.1.2 d.pivot true),d.rectangle)

end Patch

end

/-! The sparse record contains the fixed-price certificate needed by D.3. -/
section
variable {d : Patch F} {z : Palette} {y : Leaf F} {p₀ : Mem ℤ}

structure Tones (z : Palette) (L : Set (Fin n)) (s : Fin n → ℤ) : Prop where
  sign : ∀ i ∈ L, s i = if z.1 i.val then 1 else -1
  whereRow : ∀ i ∈ L, z.1 i.val = true → ∃ k < z.2.1, z.2.2 k = i.val

structure Shows (y : Leaf F) (z : Palette) (L S : Set (Fin n)) (p : Fin n → ℤ)
    (M : (Fin n → F) ≃ₗ[F] (Fin n → F)) (Z : Form F (Fin n → F)) : Prop where
  matrix : SparseMap.Represents y.1.1 L S p M
  used : ∀ i : Fin n, y.1.2 i.val = true ↔ i ∈ S
  block : ∀ i ∈ L, ∀ j ∈ L, value y z i.val j.val = Z.val (axis F i) (axis F j)

structure Offered (d : Patch F) (L : Set (Fin n)) (b : Fin n) (A : Form F (Fin n → F)) : Prop where
  place : d.pivot = b.val
  table : ∀ i ∈ L, ∀ j ∈ L, d.data i.val j.val = A.val (axis F i) (axis F j)

theorem start (F : Type) [Field F] (z : Palette)
    (cells : Listed u L) (p₀ : Mem ℤ) (eq : ∀ i ∈ L, p₀ i.val = p i) :
    Shows (blank F u p₀) z L ∅ p
      (LinearEquiv.refl F (Fin n → F)) (emptyForm F (Fin n)) := by
  refine ⟨⟨cells,fun _ _ => rfl,Set.empty_subset _,eq,none_listed,fun _ _ _ => rfl,
    fun _ e => e.elim⟩,by simp [blank],?_⟩
  intro i _ j _
  change Flip.cell (0,z.1,(fun _ _ => (0:F))) _ _ = 0
  simp [Flip.cell]

theorem Shows.line_at (h : Shows y z L S p M Z) (t : i ∈ L) (j : Fin n) :
    line y i.val j.val = M (axis F i) j := by
  simp only [line,h.used]
  split
  next e => exact h.matrix.read j e i t
  next e => simp [h.matrix.fixed j e,axis,Pi.single_apply,Fin.ext_iff]

theorem Shows.append (h : Shows y z L S p M Z) (b : Fin n) :
    Listed (mark y b.val) (insert b S) := by
  unfold mark
  simp only [h.used]
  split
  next e => rw [Set.insert_eq_of_mem e]; exact h.matrix.names
  next e => exact Listed.insert h.matrix.names e

theorem Shows.changed (h : Shows y z L S p M Z) (i b : Fin n) :
    store y.1.2 b.val true i.val = true ↔ i ∈ insert b S := by
  by_cases e : i = b
  · subst i;simp
  rw [store_other _ _ (show i.val ≠ b.val from fun g => e (Fin.ext g)),h.used]
  simp [e]

theorem narrower (y : Leaf F) (k : ℕ) : (mark y k).1 ≤ y.1.1.width+1 := by
  unfold mark
  split
  · exact Nat.le_succ _
  exact le_rfl

/-! The new transposed row is computed from the entries at old pivot addresses only. -/
section
variable (h : Shows d.old d.colors L S p M Z) (q : Offered d L b A) (mem : b ∈ L)

include h q mem

theorem extended (t : i ∈ L) :
    d.extend i.val = (M.trans (column b A)) (axis F i) b := by
  let v := M (axis F i) - axis F i
  have r (j : Fin n) (e : j ∉ S) : v j = 0 := by
    simp [v,h.matrix.fixed j e]
  have w : (∑ k : Fin d.keys.1, d.delta i.val (d.keys.2 k.val)) =
      A.val (axis F b) v := by
    conv_rhs => rw [decompose v,map_sum]
    simp only [map_smul,smul_eq_mul]
    refine SparseMap.sparse_sum h.matrix.names (fun j => v j * A.val (axis F b) (axis F j))
      (fun j e => by rw [r j e,zero_mul]) (d.delta i.val) ?_
    intro j g
    rw [Patch.delta,h.matrix.read j g i t,Patch.foot,q.place,q.table b mem j (h.matrix.subset g)]
    simp [v,axis,Pi.single_apply,Fin.ext_iff]
  rw [Patch.extend,q.place,h.line_at t b,w,Patch.foot,q.place,q.table b mem i t,
    LinearEquiv.trans_apply,column,step_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp [v,axis]

theorem wrote (t : i ∈ L) : d.row i.val = (M.trans (column b A)) (axis F i) b :=
  (Listed.read h.matrix.cells 0 d.extend t).trans (extended h q mem t)

theorem show_next {p₁ s₁ : Fin n → ℤ} {Z₁ : Form F (Fin n → F)}
    {G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} (k : Compact L (insert b S) p₁ s₁ a b (M.trans (column b A)) Z₁ G₁) :
    SparseMap.Represents d.tabulate L (insert b S) p (M.trans (column b A)) := by
  refine ⟨h.matrix.cells,k.locality,k.marks,h.matrix.price,?_,k.sparse,?_⟩
  · change Listed (mark _ _) _
    rw [q.place];exact h.append _
  intro j e i t
  change store d.old.1.1.body d.pivot d.row j.val i.val = _
  rw [q.place]
  by_cases c : j = b
  · subst j
    rw [store_same]
    exact wrote h q mem t
  rw [store_other _ _ (show j.val ≠ b.val from fun g => c (Fin.ext g)),
    h.matrix.read j (e.resolve_left c) i t,LinearEquiv.trans_apply,column,step_apply]
  simp [axis,c]

end

/-! The two correction terms of the alternating pullback use the old pivot row and old pivot column. -/
theorem erased (q : Offered d L b A) (f : i ∈ L) (g : j ∈ L) :
    d.loose i.val j.val = (without b A).val (axis F i) (axis F j) := by
  rw [Patch.loose,q.place]
  by_cases e : i = b
  · subst i;rw [ite_eq_left rfl,without_at];rfl
  rw [ite_eq_right (show i.val ≠ b.val from fun h => e (Fin.ext h))]
  by_cases a : j = b
  · subst j;rw [ite_eq_left rfl,Form.skew,without_at,LinearMap.zero_apply,neg_zero]
  rw [ite_eq_right (show j.val ≠ b.val from fun h => a (Fin.ext h)),
    without_entry A e a,q.table i f j g]

theorem no_pivot (b : Fin n) (A : Form F (Fin n → F)) (x : Fin n → F) :
    (without b A).val x (axis F b) = 0 := by
  rw [Form.skew,without_at,LinearMap.zero_apply,neg_zero]

theorem contact (h : Shows d.old d.colors L S p M Z) (q : Offered d L b A) (u : b ∈ L)
    (f : i ∈ L) (g : j ∈ L) :
    d.entry i.val j.val = (update b A Z).val (axis F i) (axis F j) := by
  rw [Patch.entry,erased q f g]
  simp only [Patch.foot,Patch.oldZ,q.place,q.table b u i f,q.table b u j g,
    h.block i f j g,h.block b u j g,h.block i f b u]
  let x := (column b A).symm (axis F i)
  let y := (column b A).symm (axis F j)
  change _ = Z.val x y + (without b A).val x y
  simp only [x,y,column,step_inverse,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,without_at,no_pivot,LinearMap.zero_apply,Z.alt]
  ring

/-! The updated record encodes exactly the same two factors as the D.2 conjugation law. -/
theorem set_row (h : Shows d.old d.colors L S p M Z) (q : Offered d L b A)
    (u : b ∈ L) (v : Tones d.colors L s)
    (f : i ∈ L) (g : j ∈ L) (e : d.colors.1 i.val = true) :
    d.rectangle i.val j.val = (update b A Z).val (axis F i) (axis F j) := by
  rw [Patch.rectangle,index,steps_at _ _ _ _ _ (v.whereRow i f e),Patch.stripe]
  exact (Listed.read h.matrix.cells _ (d.entry i.val) g).trans (contact h q u f g)

theorem read_next (h : Shows d.old d.colors L S p M Z) (q : Offered d L b A)
    (u : b ∈ L) (v : Tones d.colors L s)
    (k : Strict p s (update b A Z)) (f : i ∈ L) (g : j ∈ L) :
    value d.next d.colors i.val j.val = (update b A Z).val (axis F i) (axis F j) := by
  change Flip.cell (0,d.colors.1,d.rectangle) _ _ = _
  simp only [Flip.cell]
  split
  next e => exact set_row h q u v f g e
  next w =>
    split
    next e => rw [zero_sub,set_row h q u v g f e,Form.skew,neg_neg]
    next x =>
      symm
      by_contra m
      have y := (k i j m).2
      simp [v.sign i f,v.sign j g,w,x] at y

theorem patched
    (h : Shows d.old d.colors L S (switch a p) M Z)
    (v : Tones d.colors L (switch a s))
    (q : Offered d L b A) (u : b ∈ L)
    (k : Compact L (insert b S) p s a b (M.trans (column b A)) (update b A Z) G) :
    Shows d.next d.colors L (insert b S) (switch a p) (M.trans (column b A)) (update b A Z) := by
  refine ⟨show_next h q u k,?_,fun _ f _ g => read_next h q u v k.strict f g⟩
  intro i
  change store d.old.1.2 d.pivot true i.val = true ↔ _
  rw [q.place]
  exact h.changed i b

theorem step_bound (d : Patch F) :
    d.next.1.1.width ≤ d.old.1.1.width+1 := narrower d.old d.pivot

/-! An outer label scan can give each visited cut its own scalar work bound. -/
theorem pay_steps {w : J → X} {c : X → Ids} {x : X → Y}
    {v : X → ℕ → Y} {U : J → ℕ → ℝ}
    (h : Budget T) (l : Fixed F c) (a : Fixed F x)
    (g : ∀ i j, j < (c (w i)).1 → 1 ≤ U i ((c (w i)).2 j))
    (b : ∀ i, (∑ j ∈ range (c (w i)).1, U i ((c (w i)).2 j)) ≤ T i)
    (y : Paid F (fun i : Tick (fun j => (c (w j)).1) =>
        (w i.1,(c (w i.1)).2 i.2.val))
        (fun i => v (w i.1) ((c (w i.1)).2 i.2.val))
        (fun i => U i.1 ((c (w i.1)).2 i.2.val))) :
    Paid F w (fun i => index (c (w i)) (x (w i)) (v (w i))) T := by
  let n := fun i => (c (w i)).1
  let s := fun i => steps (c (w i)) (x (w i)) (v (w i))
  let t := fun i j => U i ((c (w i)).2 j)
  apply Paid.amortized (n:=n) (s:=s) (U:=t) h g 1 (by simpa using b)
    (l.fst.paid _ h) (a.empty.paid _ h)
  let arg := fun j : Tick n => ((w j.1,j.2.val),s j.1 j.2.val)
  have q : Budget (fun i : Tick n => t i.1 i.2.val) := fun i => g i.1 i.2.val i.2.isLt
  have r := Paid.input (F:=F) (a:=arg) (T:=fun i => t i.1 i.2.val)
  let e := Fixed.var (F:=F) (X:=X × ℕ)
  have k := r.fst.thenFixed ((e.fst.seq l).snd.get e.snd) q
  let m := Fixed.var (F:=F) (X:=(Mem Y × ℕ) × Y)
  exact ((r.snd.pair k).pair ((r.fst.fst.pair k).seq y)).thenFixed
    (m.fst.fst.put m.fst.snd m.snd) q

theorem pay_uniform {w : J → X} {c : X → Ids} {x : X → Y}
    {v : X → ℕ → Y} {U : J → ℝ}
    (h : Budget T) (l : Fixed F c) (a : Fixed F x)
    (g : Budget U) (b : ∀ i, (c (w i)).1 * U i ≤ T i)
    (y : Paid F (fun i : Tick (fun j => (c (w j)).1) =>
        (w i.1,(c (w i.1)).2 i.2.val))
        (fun i => v (w i.1) ((c (w i.1)).2 i.2.val))
        (fun i => U i.1)) :
    Paid F w (fun i => index (c (w i)) (x (w i)) (v (w i))) T := by
  apply pay_steps (U:=fun i _ => U i) h l a (fun i _ _ => g i) _ y
  simpa using b

end

end Ledger

end NR53.Wedge.Spin.Deferred
