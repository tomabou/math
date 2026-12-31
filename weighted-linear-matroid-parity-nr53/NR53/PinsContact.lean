import NR53.Pins
import NR53.DeckGate
import NR53.DeckAllowance

/-! Geometry of one virtual witness. There is a fixed pin and one selected original direction per active child. The scalar bypass has a sign only when the two slots have opposite sides and zero total price. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery.Pins
open Matrix Finset Skew Wedge Wedge.Recover Substitute.Pool
variable {F : Type} [Field F] {N : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {c : Channels F IDs V N} {a : V → Fin N} {A : Form F (Fin N → F)}
  {i j : V} {g : ℕ}
variable {x : Deck} {r : V → Fin N}

section
open scoped Classical

structure Sites (x : Deck) (c : Channels F IDs V N) (r : V → Fin N) : Prop where
  pin : Function.Injective c.pin
  tip : Function.Injective r
  fixed : ∀ i, x.flex (c.pin i).val = false
  owner : ∀ i, x.owner (r i).val = (c.pin i).val
  classes : ∀ i, Deck.Class x (r i).val c.p c.s (c.pin i) (c.area i) (c.price i) (c.side i)
  enabled : ∀ i, x.bypass (r i).val = true → x.row (r i).val ≠ x.row (c.pin i).val
  chosen : ∀ k < x.1, x.used k = true → x.flex k = true → ∃ i, (r i).val = k

variable {Z : Type} [AddCommGroup Z] [Module F Z]

def pay (x : Deck) (r : V → Fin N) (t : V → Z) (k : ℕ) : Z :=
  if h : ∃ i, (r i).val = k then if x.bypass k then t h.choose else 0 else 0

namespace Sites
variable (s : Sites x c r)
include s

omit [Fintype V] [DecidableEq V] in
theorem active (i : V) : x.flex (r i).val = true := (s.classes i).flex

omit [Fintype V] [DecidableEq V] in
theorem distinct : x.Distinct := by
  intro k d l h a b u v e
  obtain ⟨i,rfl⟩ := s.chosen k d a u
  obtain ⟨j,rfl⟩ := s.chosen l h b v
  rw [s.owner,s.owner] at e
  rw [s.pin (Fin.ext e)]

omit [DecidableEq V] [Module F Z] in
theorem pay_at (t : V → Z) (i : V) :
    pay x r t (r i).val = if x.bypass (r i).val then t i else 0 := by
  have u : ∃ j, (r j).val = (r i).val := ⟨i,rfl⟩
  rw [pay,dite_eq_left u,s.tip (Fin.ext u.choose_spec)]

omit [DecidableEq V] [Module F Z] in
theorem free (t : V → Z) (i : V)
    (e : c.p (c.pin i) + c.price i = 0 ∧ c.s (c.pin i) + c.side i = 0) :
    pay x r t (r i).val = t i := by
  rw [s.pay_at,ite_eq_left ((s.classes i).free.mpr e)]

omit [Fintype V] [DecidableEq V] in
theorem separate (k : Fin N) (d : x.flex k.val = true) (i : V) : (c.pin i).val ≠ k.val := by
  intro e
  rw [← e,s.fixed] at d
  contradiction

theorem direction (k : Fin N) (d : x.flex k.val = true) :
    column c k = inject (axis F k) := by
  rw [column,miss F (s.separate k d)]
  rfl

theorem anchor (i : V) : column c (c.pin i) = (axis F (c.pin i),axis F (i,false)) := by
  rw [column,hit F s.pin]

end Sites

end

/-! Lift a physical rectangular layout to the private scalar lines for every child. A disabled scalar yields a zero line and can never force a determinant change. -/
section
variable {Z : Type} [AddCommGroup Z] [Module F Z]
  {D : Grid F} {B : Form F Z} {μ : Mem Z} {t : V → Z}

structure Base (x : Deck) (D : Grid F) (B : Form F Z) (μ : Mem Z) : Prop where
  same : ∀ i < x.1, ∀ j < x.1, x.present i → x.present j →
    x.row i = x.row j → B.val (μ i) (μ j) = 0
  grid : ∀ i < x.1, ∀ j < x.1, x.present i → x.present j →
    x.row i = true → x.row j = false → D (x.num i) (x.num j) = B.val (μ i) (μ j)

omit [DecidableEq V] in
theorem Sites.physical (s : Sites x c r) (b : Base x D B μ)
    (h : ∀ i j, j < x.1 → B.val (t i) (μ j) = if (c.pin i).val=j then -1 else 0)
    (q : ∀ i j, B.val (t i) (t j) = 0) :
    Deck.Physical x D B μ (pay x r t) := by
  refine ⟨b.same,b.grid,?_,?_,?_⟩
  · intro k p y z j a
    obtain ⟨i,rfl⟩ := s.chosen k p y z
    rw [s.pay_at,Deck.touch,s.owner]
    cases u : x.bypass (r i).val <;> simp [h i j a]
  · intro k p y z j _ e u
    obtain ⟨i,rfl⟩ := s.chosen k p y z
    rw [Deck.touch,s.owner,Bool.and_eq_true_iff,decide_eq_true_iff] at u
    exact s.enabled i u.1 (e.trans (congrArg x.row u.2.symm))
  intro k p y z j a u v
  obtain ⟨i,rfl⟩ := s.chosen k p y z
  obtain ⟨l,rfl⟩ := s.chosen j a u v
  rw [s.pay_at,s.pay_at]
  split_ifs <;> simp [q]

end

/-! At the root, keep every prescribed singleton at its original address. Neither the number nor the side of those singletons is fixed by the program. -/
section
variable {D : Grid F} {Z : Finset (Fin N)}

def rootAt (c : Channels F IDs V N) (r : V → Fin N) (Z : Finset (Fin N)) : Main Z V → Fin N
  | .inl i => i.val
  | .inr (i,false) => c.pin i
  | .inr (i,true) => r i

def rootId (c : Channels F IDs V N) (r : V → Fin N) (Z : Finset (Fin N)) :=
  Fin.val ∘ rootAt c r Z

def rootCol (c : Channels F IDs V N) (j : ℕ) : Body F (Fin N) V :=
  if h : j<N then column c ⟨j,h⟩ else 0

@[simp] theorem root_axis (i : Fin N) : rootCol c i.val = column c i :=
  dite_eq_left i.isLt

theorem root_regular (s : Regular ((A.table (axis F)).submatrix (rootAt c r Z) (rootAt c r Z))) :
    Regular ((cross A).table (rootCol c ∘ rootId c r Z)) := by
  have e : (cross A).table (rootCol c ∘ rootId c r Z) =
      (A.table (axis F)).submatrix (rootAt c r Z) (rootAt c r Z) := by
    ext i j
    simp [rootId,Form.table,contact]
  exact e.symm ▸ s

theorem Sites.root_physical (s : Sites x c r) (m : x.1 = N)
    (b : Base x D (cross A) (rootCol c)) :
    Deck.Physical x D (cross A) (rootCol c) (pay x r (token F (Fin N))) := by
  apply s.physical b _ (pair_zero A)
  intro i j h
  let k : Fin N := ⟨j,h.trans_eq m⟩
  exact (congrArg ((cross A).val (token F (Fin N) i)) (root_axis (c:=c) k)).trans
    (scalar A s.pin i k)

theorem Sites.root_model (s : Sites x c r)
    (g : ∀ i : ↥Z, x.flex i.val.val = false) (o : ∀ i, c.pin i ∉ Z) :
    Deck.Model x (rootId c r Z) (rootCol c) (pay x r (token F (Fin N)))
      inject c (c.fixedRoot Z) := by
  refine ⟨?_,s.classes,?_,?_,fun _ _ => id,?_⟩
  · change ∀ k : Main Z V, x.flex (rootId c r Z k) = true ↔
      ∃ i, Sum.inr (i,true) = k
    rintro (i|⟨i,_|_⟩) <;> simp [rootId,rootAt,g,s.fixed,s.active]
  · intro i d _
    rw [root_axis]
    exact s.direction _ d
  · rintro (j|⟨i,_|_⟩) h u
    · change inject (axis F j.val) = rootCol c j.val.val
      rw [root_axis,column,miss F (a:=c.pin) (fun k e => o k ((Fin.ext e : c.pin k = j.val).symm ▸ j.property))]
      rfl
    · change seat _ _ (i,false) = rootCol c (c.pin i).val
      rw [Recover.fixed,root_axis,s.anchor]
      rfl
    exact False.elim (h (s.active i))
  intro i u d
  exact Channels.at_variable (c:=c) (Z:=Z) (u:=u) (i:=i) d
    (pay x r (token F (Fin N))) (j:=(r i).val) (s.free _ i)

/-! A regular virtual root on any prescribed set of singletons supplies the full incoming matrix without a further determinant computation. -/
section
variable {K : Matrix (Fin N) (Fin N) F} {L : Finset (Fin N)}
  {g : Bool → Child F IDs}

structure FixedSet (x : Deck) (c : Channels F IDs V N) (r : V → Fin N) (L : Finset (Fin N))
    (D : Grid F) (K : Matrix (Fin N) (Fin N) F) : Prop extends Sites x c r where
  dim : x.1 = N
  reserved : ∀ i : ↥L, x.flex i.val.val = false
  apart : ∀ i, c.pin i ∉ L
  used : ∀ i : Fin N, x.used i.val = true ↔ i ∈ Set.range (rootAt c r L)
  valid : Regular (K.submatrix (rootAt c r L) (rootAt c r L))
  alt : Alt K
  zero : ∀ i j : Fin N, x.present i.val → x.present j.val →
    x.row i.val = x.row j.val → K i j = 0
  grid : ∀ i j : Fin N, x.present i.val → x.present j.val →
    x.row i.val = true → x.row j.val = false → D (x.num i.val) (x.num j.val) = K i j

namespace FixedSet
variable (h : FixedSet x c r L D K)
include h

omit [DecidableEq V] in
theorem names : Deck.Names x (rootId c r L) := by
  have p := ((range_regular _ _).mp h.valid).1
  refine ⟨Fin.val_injective.comp p,fun v => (rootAt c r L v).isLt.trans_eq h.dim.symm,
    fun v => (h.used _).mpr ⟨v,rfl⟩,?_⟩
  intro k m u
  obtain ⟨v,e⟩ := (h.used ⟨k,m.trans_eq h.dim⟩).mp u
  exact ⟨v,congrArg Fin.val e⟩

theorem base : Base x D (cross (matrixForm h.alt)) (rootCol c) := by
  constructor
  · intro i m j n u v s
    let a : Fin N := ⟨i,m.trans_eq h.dim⟩
    let b : Fin N := ⟨j,n.trans_eq h.dim⟩
    change (cross (V:=V) (matrixForm h.alt)).val (rootCol c a.val) (rootCol c b.val) = _
    rw [root_axis,root_axis,contact,matrix_at]
    exact h.zero _ _ u v s
  intro i m j n u v a b
  let t : Fin N := ⟨i,m.trans_eq h.dim⟩
  let w : Fin N := ⟨j,n.trans_eq h.dim⟩
  change _ = (cross (V:=V) (matrixForm h.alt)).val (rootCol c t.val) (rootCol c w.val)
  rw [root_axis,root_axis,contact,matrix_at]
  exact h.grid t w u v a b

theorem regular :
    Regular ((cross (matrixForm h.alt)).table (rootCol c ∘ rootId c r L)) := by
  apply root_regular
  have u : (matrixForm h.alt).table (axis F) = K := by ext i j; exact matrix_at h.alt i j
  rw [u];exact h.valid

theorem ready [Nonempty (Main L V)] [DecidableEq F]
    (t : Deck.Responds x (rootId c r L) c (c.fixedRoot L) g) :
    Proper (x.pool true F) (x.pool false F) (x.table D)
      noneChosen noneChosen (g true) (g false) :=
  Deck.ready h.names (h.root_physical h.dim h.base) h.regular
    (h.root_model h.reserved h.apart) t

end FixedSet

end

end

/-! The root has the same mandatory singleton set as the given support. The total fee is computed on the returned mask, including every selected descendant and no unselected candidate. -/
section
variable {D : Grid F} {d z : Fin N → F}
variable [DecidableEq F] {H : Type} {p : ℕ} {tag : V → H} {Q : H → Tagged F (Fin N) (Fin p)}
  {g : Bool → Child F IDs} {o : Results F IDs}
variable {K : Matrix (Fin N) (Fin N) F} {L : Finset (Fin N)}
  {S : Set H} {π σ : Fin N → ℤ} {cost : Fin p → ℤ} {block : H → Set (Fin p)}

theorem FixedSet.result (h : FixedSet x c r L D K)
    (t : Deck.Responds x (rootId c r L) c (c.fixedRoot L) g)
    (v : Substitute.Pool.Solved (x.pool true F) (x.pool false F) (x.table D)
      noneChosen noneChosen (g true) (g false) o)
    (a₀ : Function.Injective tag) (w : ∀ i, tag i ∈ S)
    (m : ∀ i u, Q (tag i) (chosen p u) = c.member i u)
    (pr : Channels.Priced (fun j => forget (Q j)) S π σ)
    (e : Compatible π σ A (matrixForm h.alt))
    (fees : ∀ j ∈ S, Recover.Priced (Q j) (block j) cost) (dis : S.PairwiseDisjoint block) :
    let u := chosen p (collect p (x.n true) o)
    (∑ j ∈ u, cost j) = -(∑ j ∈ L, π j) ∧
      ∃ y v, Use Q S u (-(∑ j ∈ L, π j)) (-(∑ j ∈ L, σ j)) y v ∧
        vac (A.C (fixedAxes F L * y)) ≠ 0 := by
  have f := h.root_physical h.dim h.base
  have l := h.names.square f h.regular
  have n := h.root_model h.reserved h.apart
  exact Channels.named_root (n.given t h.names l) v f.display a₀ w (n.placed h.names l)
    (fun i => m i _) pr e fees dis

end

end NR53.Recovery.Pins
