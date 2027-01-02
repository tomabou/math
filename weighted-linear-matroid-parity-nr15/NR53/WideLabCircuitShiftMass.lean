import NR53.WideLabCircuitCompiled
import NR53.EnumLabels

/-! Record the effect of a whole set of insertions, separating the old positions, their mandatory partners, and the untouched coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Circuit
section
open Matrix Finset Module Skew Crop
open scoped Classical
variable {F I J : Type} [Field F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "E" => Ext F (J → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {e : I ↪ J} {z z' y : J} {W : List J}
  {L S : Set I} {a b i j : I} {X : List I}
  {A H Z : Form F (I → F)} {K : Form F (J → F)}
  {P : (J → F) →ₗ[F] (I → F)} {B C G : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {M : (I → F) ≃ₗ[F] (I → F)} {f : (I → F) →ₗ[F] (I → F)}
  {p s : I → ℤ}
variable {V₀ : Type} {g h : V₀} {l : List V₀}
variable {O T U : Set J} {Q R N : Part F J} {pieces edits : V₀ → Part F J}
  {groups : V₀ → Set J}
variable {old new : V₀ → J} {drop : J → Bool} {source : J → J}
  {side : J → Bool} {s₀ : Set V₀}

structure Independent (old new : V₀ → J) : Prop where
  left : Function.Injective old
  right : Function.Injective new
  apart : ∀ g h, old g ≠ new h

structure Wiring (old new : V₀ → J) (Q : Part F J)  : Prop extends Independent old new where
  initial : ∀ g, Q.transfer (axis F (old g)) = 0 ∧
    Q.contact.val (axis F (old g)) = -coord F (new g)
  into : ∀ g, Q.transfer (axis F (new g)) = axis F (old g) ∧
    Q.contact.val (axis F (new g)) = coord F (old g)
  away : ∀ y, y ∉ Set.range old → y ∉ Set.range new →
    Q.transfer (axis F y) = axis F y ∧ Q.contact.val (axis F y) = 0

theorem wiring (old new : V₀ → J)
    (d : ∀ i j, i ≠ j → Disjoint (groups i) (groups j))
    (o : ∀ i, old i ∈ groups i) (v : ∀ i, new i ∈ groups i)
    (k : ∀ i, old i ≠ new i) (u : l.Nodup) (a : ∀ i, i ∈ l) :
    Wiring old new (Part.series (fun i => moving F (old i) (new i)) l) := by
  let q := fun i => moving F (old i) (new i)
  have f (i) : Quiet (groups i) (q i) := .moving (o i) (v i)
  have ident (i j) {x} (m : x ∈ groups i) (n : x ∈ groups j) : i = j := by
    by_contra e
    exact Set.disjoint_left.mp (d i j e) m n
  refine ⟨⟨fun i j h => ident i j (o i) (h.symm ▸ o j),
    fun i j h => ident i j (v i) (h.symm ▸ v j),?_⟩,?_,?_,?_⟩
  · intro i j e
    obtain rfl := ident i j (o i) (e.symm ▸ v j)
    exact k _ e
  · intro i
    obtain ⟨m,n⟩ := Quiet.active f d u (a i) (o i)
    refine ⟨m.trans (slot_clear (k i)),n.trans ?_⟩
    change (arc (new i) (coord F (old i))).val _ = _
    rw [arc_val]
    simp [axis,coord,(k i).symm]
  · intro i
    obtain ⟨m,n⟩ := Quiet.active f d u (a i) (v i)
    refine ⟨m.trans (slot_at (k i)),n.trans ?_⟩
    change (arc (new i) (coord F (old i))).val _ = _
    rw [arc_val]
    simp [axis,coord,k i]
  intro y h j
  have p (i) : Quiet ({old i,new i} : Set J) (q i) :=
    .moving (Set.mem_insert ..) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  apply Quiet.idle_axis p
  rintro i _ (a|b)
  · exact h ⟨i,a.symm⟩
  exact j ⟨i,(Set.mem_singleton_iff.mp b).symm⟩

/-! The source map points each mandatory coordinate at its predecessor and fixes every other coordinate. -/
structure Selection (old new : V₀ → J) (drop : J → Bool) (source : J → J) : Prop where
  remove : ∀ i, drop i = true ↔ i ∈ Set.range old
  earlier : ∀ g, source (new g) = old g
  unmarked : ∀ i ∉ Set.range new, source i = i

theorem Selection.source_eq (v : Selection old new drop source)
    (u : Independent old new) {i : J} (f : drop i = false) (g : V₀) :
    source i = old g ↔ i = new g := by
  refine ⟨fun e => ?_,fun e => e.symm ▸ v.earlier g⟩
  by_cases m : i ∈ Set.range new
  · obtain ⟨j,rfl⟩ := m
    rw [v.earlier] at e
    rw [u.left e]
  rw [v.unmarked _ m] at e
  have z := (v.remove i).mpr ⟨g,e.symm⟩
  simp [f] at z

theorem Wiring.read (w : Wiring old new Q) (v : Selection old new drop source) (i : J) :
    Q.transfer (axis F i) = if drop i then 0 else axis F (source i) := by
  cases h : drop i
  · by_cases d : i ∈ Set.range new
    · obtain ⟨g,rfl⟩ := d
      rw [v.earlier];exact (w.into _).1
    have m : i ∉ Set.range old := fun p => by
      have := (v.remove _).mpr p
      simp [h] at this
    rw [v.unmarked _ d];exact (w.away _ m d).1
  obtain ⟨g,rfl⟩ := (v.remove _).mp h
  exact (w.initial _).1

/-! The old pin has just one unit contact after insertion. Its side changes and the mandatory coordinate inherits the original side. -/
theorem Wiring.alone (w : Wiring old new Q) (v : Selection old new drop source)
    {i j : J} (a : drop i = false) (b : drop j = false) :
    Q.contact.val (axis F i) (axis F j) = 0 := by
  have r (y) (c : drop y = false) : y ∉ Set.range old :=
    fun d => by have h := (v.remove _).mpr d; simp [c] at h
  by_cases h : i ∈ Set.range new
  · obtain ⟨g,rfl⟩ := h
    have m : old g ≠ j := fun e => r _ b ⟨g,e⟩
    rw [(w.into _).2]
    simp [coord,axis,m]
  rw [(w.away _ (r _ a) h).2,LinearMap.zero_apply]

theorem Wiring.unit (w : Wiring old new Q) (v : Selection old new drop source)
    {i j : J} (a : drop i = false) (b : drop j = true) :
    Q.contact.val (axis F i) (axis F j) = if source i = j then 1 else 0 := by
  obtain ⟨g,rfl⟩ := (v.remove _).mp b
  rw [Q.contact.skew,(w.initial g).2,LinearMap.neg_apply,neg_neg]
  simp [coord,axis,Pi.single_apply,v.source_eq w.toIndependent a,eq_comm]

theorem Wiring.retired (w : Wiring old new Q) (v : Selection old new drop source)
    {i j : J} (a : drop i = true) (b : drop j = true) :
    Q.contact.val (axis F i) (axis F j) = 0 := by
  obtain ⟨g,rfl⟩ := (v.remove _).mp a
  obtain ⟨h,rfl⟩ := (v.remove _).mp b
  rw [(w.initial _).2]
  simp [coord,axis,(w.apart h g).symm]

def stepColor (drop : J → Bool) (source : J → J) (side : J → Bool) (i : J) :=
  if drop i then !(side i) else side (source i)

def stepEntry (drop : J → Bool) (source : J → J) (K : Form F (J → F)) (i j : J) :=
  if drop i then if drop j then 0 else if source j = i then -1 else 0
  else if drop j then if source i = j then 1 else 0
  else physical K (source i) (source j)

theorem Wiring.step (w : Wiring old new Q) (v : Selection old new drop source)
    (K : Form F (J → F)) (i j : J) :
    physical (Q.add K) i j = stepEntry drop source K i j := by
  change Q.contact.val (axis F i) (axis F j) +
    K.val (Q.transfer (axis F i)) (Q.transfer (axis F j)) = _
  rw [w.read v,w.read v,stepEntry]
  cases a : drop i <;> cases b : drop j
  · rw [w.alone v a b,zero_add];rfl
  · simp [w.unit v a b]
  · rw [Q.contact.skew,w.unit v b a]
    by_cases h : source j = i <;> simp [h]
  simp [w.retired v a b]

/-! Bipartite storage survives simultaneous insertion. Only the new mandatory positions and the vacated coordinates can acquire a new side. -/
theorem Wiring.grade (w : Wiring old new Q) (v : Selection old new drop source)
    (b : Graded (physical K) side Bool.not) :
    Graded (physical (Q.add K)) (stepColor drop source side) Bool.not := by
  intro i j h
  rw [w.step v,stepEntry] at h
  unfold stepColor
  cases a : drop i <;> cases d : drop j <;> simp only [a,d,ite_true,Bool.false_eq_true,ite_false] at h ⊢
  · exact b _ _ h
  · have t : source i = j := by by_contra m; simp [m] at h
    simp [t]
  · have t : source j = i := by by_contra m; simp [m] at h
    simp [t]
  exact (h rfl).elim

theorem Wiring.unchanged (_w : Wiring old new Q) (v : Selection old new drop source)
    (side : J → Bool) {i : J} (o : i ∉ Set.range old) (d : i ∉ Set.range new) :
    stepColor drop source side i = side i := by
  simp only [stepColor,v.remove,v.unmarked i d,ite_eq_right o]

end

/-! Build a contact table using a scan for the row list and then one scalar evaluation for each cell of the requested rows. -/
section
open Finset Matrix Module Skew
open scoped Classical
variable {F V X : Type} [Field F] [DecidableEq F]
  {n m N r k : ℕ} {ι : Type*} {T : ι → ℝ}
  {w : X → ℕ} {c : X → Mem Bool} {h : X → Grid F}
  {a : ι → X} {x : X} {σ : Fin n → Bool}
  {H K : Form F (Fin n → F)} {b : Flip.Board F} {i j : Fin n}
  {old new : V → Fin n} {drop : Fin n → Bool} {source : Fin n → Fin n}
  {Q : Part F (Fin n)}

def paint (w : X → ℕ) (c : X → Mem Bool) (h : X → Grid F) (x : X) : Flip.Board F :=
  (w x,tab false (w x) (c x),Ledger.index (enumerate (c x) (w x))
    (fun _ => 0) (fun i => tab 0 (w x) (h x i)))

theorem colored (u : w x = n) (d : ∀ i : Fin n, c x i.val = σ i)
    (e : ∀ i j : Fin n, σ i = true → h x i.val j.val = physical H i j)
    (g : Graded (physical H) σ Bool.not) :
    Flip.Encodes (paint w c h x) (physical H) σ := by
  refine ⟨u,fun i => (tab_in _ _ (i.isLt.trans_eq u.symm)).trans (d i),?_,H.table_alt _,g⟩
  intro i j f
  have m := (enumerate_spec (c x) (w x)).all _ (i.isLt.trans_eq u.symm) ((d i).trans f)
  unfold paint
  change Ledger.index (enumerate (c x) (w x)) (fun _ => 0)
    (fun i => tab 0 (w x) (h x i)) _ _ = _
  rw [Ledger.index,Ledger.steps_at _ _ _ _ _ m,tab_in _ _ (j.isLt.trans_eq u.symm)]
  exact e _ _ f

theorem row_number {c : Mem Bool} (u : m = n) (d : ∀ i : Fin n, c i.val = σ i) :
    (enumerate c m).1 = Ledger.tally σ := by
  subst m
  let P := univ.filter (fun i => σ i)
  have a (i : Fin n) : i ∈ P ↔ c i.val := by simp [P,d]
  exact ((enumerate_spec c n).named a rfl).1

theorem paid_paint (v : Fixed F w) (f : Fixed F (fun y : X × ℕ => c y.1 y.2))
    (g : Fixed F (fun y : (X × ℕ) × ℕ => h y.1.1 y.1.2 y.2))
    (a : ι → X) (b : Budget T) (q : ∀ i, (w (a i):ℝ) ≤ T i)
    (l : ∀ i, ((enumerate (c (a i)) (w (a i))).1:ℝ) * ((w (a i):ℝ)+1) ≤ T i) :
    Paid F a (fun i => paint w c h (a i)) T := by
  let k := fun i => enumerate (c (a i)) (w (a i))
  have u : Paid F a k T := v.enumerate f a b q
  refine (v.paid a b).pair ((v.payTab (.bit false) f a b q).pair ?_)
  apply (Paid.input.pair u).seq
  let U := fun i => (w (a i):ℝ)+1
  refine Ledger.pay_uniform (w:=fun i => (a i,k i)) (U:=U)
    (v:=fun x i => tab 0 (w x.1) (h x.1 i)) b Fixed.right (Fixed.lit 0).empty
    (fun _ => by simp [U]) l ?_
  let y := Fixed.var (F:=F) (X:=(X × Ids) × ℕ)
  let z := Fixed.var (F:=F) (X:=((X × Ids) × ℕ) × ℕ)
  exact (y.fst.fst.seq v).payTab (.lit 0)
    (((z.fst.fst.fst.pair z.fst.snd).pair z.snd).seq g)
    _ (fun _ => by simp [U]) (fun _ => le_add_of_nonneg_right zero_le_one)

/-! The shift operation is evaluated on the requested rows, with a constant number of reflected point reads for the carried contacts. -/
section

abbrev Shift (F : Type) := Flip.Board F × Mem Bool × Mem ℕ

namespace Shift
variable (v : Shift F)

def next (i : ℕ) :=
  if v.2.1 i then !(v.1.2.1 i) else v.1.2.1 (v.2.2 i)

def entry (i j : ℕ) :=
  if v.2.1 i then if v.2.1 j then 0 else if v.2.2 j = i then -1 else 0
  else if v.2.1 j then if v.2.2 i = j then 1 else 0
  else Flip.cell v.1 (v.2.2 i) (v.2.2 j)

def result : Flip.Board F := paint (fun v => v.1.1) next entry v

def ready (v : Shift F) (drop : Fin n → Bool) (source : Fin n → Fin n) :=
  (∀ i : Fin n, v.2.1 i.val = drop i) ∧ (∀ i : Fin n, v.2.2 i.val = (source i).val)

variable {v}

theorem ready.color (u : v.ready drop source) (g : Flip.Encodes v.1 (physical K) σ)
    (i : Fin n) :
    v.next i.val = stepColor drop source σ i := by
  rw [next,u.1,u.2,g.color,g.color]
  rfl

theorem ready.done (u : v.ready drop source) (g : Flip.Encodes v.1 (physical K) σ)
    (w : Wiring old new Q) (s : Selection old new drop source) :
    Flip.Encodes v.result (physical (Q.add K)) (stepColor drop source σ) := by
  refine colored (x:=v) (w:=fun t => t.1.1) (c:=next) (h:=entry) g.size (u.color g) ?_ (w.grade s g.graded)
  intro i j _
  rw [w.step s,entry,u.1,u.1,u.2,u.2,g.read]
  simp only [stepEntry,Fin.ext_iff]

theorem ready.count (u : v.ready drop source) (g : Flip.Encodes v.1 (physical K) σ) :
    (enumerate v.next v.1.1).1 = Ledger.tally (stepColor drop source σ) :=
  row_number g.size (u.color g)

end Shift

end

/-! The scalar program pays for each transferred entry and for the construction of the row list. -/
namespace Shift

theorem fixed_next : Fixed F (fun y : Shift F × ℕ => next y.1 y.2) := by
  let x := Fixed.var (F:=F) (X:=Shift F × ℕ)
  let c := x.fst.fst.snd.fst
  exact (x.fst.snd.fst.get x.snd).branch (c.get x.snd).neg (c.get (x.fst.snd.snd.get x.snd))

theorem fixed_entry :
    Fixed F (fun y : (Shift F × ℕ) × ℕ => entry y.1.1 y.1.2 y.2) := by
  let x := Fixed.var (F:=F) (X:=(Shift F × ℕ) × ℕ)
  let q := x.fst.fst
  let l := x.fst.snd
  let r := x.snd
  let d := q.snd.fst
  let k := q.snd.snd
  let a := d.get l
  let b := d.get r
  exact a.branch (b.branch (.lit 0) (Fixed.by_test ((k.get r).eq l) (.lit (-1)) (.lit 0)))
    (b.branch (Fixed.by_test ((k.get l).eq r) (.lit 1) (.lit 0))
      (Flip.fixed_cell q.fst (k.get l) (k.get r)))

theorem paid (a : ι → Shift F) (b : Budget T)
    (q : ∀ i, ((a i).1.1:ℝ) ≤ T i)
    (l : ∀ i, ((enumerate (a i).next (a i).1.1).1:ℝ) * (((a i).1.1:ℝ)+1) ≤ T i) :
    Paid F a (fun i => (a i).result) T :=
  paid_paint (w:=fun v : Shift F => v.1.1) (c:=next) (h:=entry)
    Fixed.left.fst fixed_next fixed_entry a b q l

end Shift

/-! A conservative bound on the number of additional rows uses the two endpoints of each moved coordinate. -/
theorem change_mass [Fintype V] (w : Wiring old new Q) (v : Selection old new drop source)
    (σ : Fin n → Bool) :
    Ledger.tally (stepColor drop source σ) ≤ Ledger.tally σ + 2 * Fintype.card V := by
  let t := univ.filter (fun i => σ i)
  have b : (univ.filter (fun i => stepColor drop source σ i)) ⊆
      t ∪ (univ.image old ∪ univ.image new) := by
    intro i a
    rw [mem_union,mem_union]
    by_cases c : i ∈ Set.range old
    · obtain ⟨g,rfl⟩ := c
      exact .inr (.inl (mem_image.mpr ⟨g,mem_univ _,rfl⟩))
    by_cases d : i ∈ Set.range new
    · obtain ⟨g,rfl⟩ := d
      exact .inr (.inr (mem_image.mpr ⟨g,mem_univ _,rfl⟩))
    exact .inl (mem_filter.mpr ⟨mem_univ _,
      (w.unchanged v σ c d).symm.trans (mem_filter.mp a).2⟩)
  refine (card_le_card b).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  exact (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq
    (by rw [card_univ,two_mul]))

end

end NR53.Wedge.Spin.Deferred.Circuit
