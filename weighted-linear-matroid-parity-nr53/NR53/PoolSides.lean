import NR53.PoolTable
import NR53.PoolBatch
import NR53.RecoverMerged

/-! Local interpretation of the columns. A bound child must return its actual response. A pin or terminal is held fixed for every family of responses. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Skew Wedge Wedge.Recover
variable {F Y : Type} [Field F]
namespace Pool
variable {x : Pool F} {j N : ℕ} {z v : Mem F} {d : F}

section
variable {V K Z : Type} [AddCommGroup Z] [Module F Z]
  {U : Mem Z}

section

structure Meaning (F Y V K Z : Type) where
  site : V ↪ K
  actual : V → Bundle F Y → Prop
  vector : (V → Bundle F Y) → K → Z

namespace Meaning
variable {M : Meaning F Y V K Z} {k : K} {y : Y}
  {g : Child F Y} {u : Pick F (Bundle F Y)}

def Result (M : Meaning F Y V K Z) (x : Pool F) (U : Mem Z) (j : ℕ) (k : K)
    (u : Pick F (Bundle F Y)) :=
  (∀ i, M.site i = k → M.actual i u.2) ∧
  ∀ b, (∀ i, M.site i = k → b i = u.2) → Projects x U j u.1 (M.vector b k)

variable [DecidableEq F]

def Allowed (M : Meaning F Y V K Z) (x : Pool F) (U : Mem Z) (y : Y) (g : Child F Y)
    (j : ℕ) (k : K) :=
  ∀ z, value x.t j x.o z x.start = 1 → value x.t j x.o z (x.act y g j z).1 ≠ 0 ∧
    M.Result x U j k (x.act y g j z)

theorem locked (a : x.active j ≠ true) (h : ∀ i, M.site i ≠ k)
    (l : ∀ b, Projects x U j x.start (M.vector b k)) : M.Allowed x U y g j k := by
  intro z p
  rw [act,ite_eq_right a]
  exact ⟨fun q => one_ne_zero (p.symm.trans q),fun i e => (h i e).elim,fun b _ => l b⟩

variable {p s : Fin N → ℤ} {h : Fin N} {L : Set (Fin N)} {w b : ℤ}
  {P : Y → FamilyOut F (Fin N)} {q : (Fin N → F) →ₗ[F] Z} {i : V}

theorem variable_ok (c : Coordinates x U j q p s h L w b)
    (a : Service x j P p s h L w b y g)
    (m : ∀ r : Bundle F Y, Recover.Graded (P r.2.2) p s h L w b r.1 (atN N r.2.1) →
      M.actual i r)
    (l : ∀ u, M.actual i (u i) →
      M.vector u (M.site i) = (u i).1 • U j + q (atN N (u i).2.1)) :
    M.Allowed x U y g j (M.site i) := by
  intro z r
  obtain ⟨p,d⟩ := a.pass z r
  have v := m _ d.2
  refine ⟨p,fun k e => M.site.injective e ▸ v,fun u e => ?_⟩
  have t := e i rfl
  rw [l u (t.symm ▸ v),t]
  exact c.result d

end Meaning

end

/-! A witness may have different numbers and types of axes on each instance. The verified scalar programs see only the two candidate tables. -/
section
variable [DecidableEq F] {r : Pool F} {W : Mem Z}
  {A : Form F Z} {E : Grid F} {y t : Y} {g f : Child F Y}
  {M : Meaning F Y V K Z} {e : Fin x.n ⊕ Fin x.n ≃ K}

section

def Stable (x : Pool F) (y : Y) (g : Child F Y) :=
  ∀ j < x.n, ∀ z, value x.t j x.o z x.start = 1 →
    value x.t j x.o z (x.act y g j z).1 ≠ 0

def Produced (x : Pool F) (y : Y) (g : Child F Y) (j : ℕ) (a : Pick F (Bundle F Y)) :=
  ∃ z, value x.t j x.o z x.start = 1 ∧ a = x.act y g j z

theorem Stable.pass (a : Stable x y g) (j : ℕ) (u : j < x.n) :
    Pass x.t x.o x.start (x.act y g) (Produced x y g) j :=
  fun z v => ⟨a _ u _ v,z,v,rfl⟩

structure Proper (x r : Pool F) (E : Grid F) (y t : Y) (g f : Child F Y) : Prop where
  dim : r.n = x.n
  pos : 0 < x.n
  lt : x.n ≤ x.t
  rt : r.n ≤ r.t
  validL : ∀ i < x.t, x.o i < x.n
  validR : ∀ i < r.t, r.o i < r.n
  start : IsUnit (table x.n x.t r.t x.o r.o E (init x.start) (init r.start))
  passL : Stable x y g
  passR : Stable r t f

abbrev ListOf (F Y : Type) := Picks F (Bundle F Y)
abbrev Results (F Y : Type) := ListOf F Y × ListOf F Y
variable {u : Results F Y}

structure Solved (x r : Pool F) (E : Grid F) (y t : Y) (g f : Child F Y)
    (u : Results F Y) : Prop where
  unit : IsUnit (table x.n x.t r.t x.o r.o E u.1 u.2)
  left : ∀ j < x.n, Produced x y g j (u.1 j)
  right : ∀ j < r.n, Produced r t f j (u.2 j)

namespace Meaning

structure Given (M : Meaning F Y V K Z) (x r : Pool F) (U W : Mem Z)
    (e : Fin x.n ⊕ Fin x.n ≃ K) (y t : Y) (g f : Child F Y) : Prop where
  dim : r.n = x.n
  left : ∀ i : Fin x.n, M.Allowed x U y g i.val (e (.inl i))
  right : ∀ i : Fin x.n, M.Allowed r W t f i.val (e (.inr i))

theorem Given.proper [Fintype K] [DecidableEq K] (a : M.Given x r U W e y t g f)
    (p : 0 < x.n) (l : x.n ≤ x.t) (b : r.n ≤ r.t)
    (v : ∀ i < x.t, x.o i < x.n) (q : ∀ i < r.t, r.o i < r.n)
    {m : K → Z} (c : Display x r U W A E)
    (h : Shows x r U W e (init x.start) (init r.start) m) (s : Regular (A.table m)) :
    Proper x r E y t g f :=
  ⟨a.dim,p,l,b,v,q,(c.regular h).mp s,
    fun i g z u => (a.left ⟨i,g⟩ z u).1,
    fun i g z u => (a.right ⟨i,g.trans_eq a.dim⟩ z u).1⟩

def get {n : ℕ} (e : Fin n ⊕ Fin n ≃ K) (u : Results F Y) (k : K) :=
  Sum.elim (fun i : Fin n => u.1 i.val) (fun i : Fin n => u.2 i.val) (e.symm k)

def returned (M : Meaning F Y V K Z) {n : ℕ} (e : Fin n ⊕ Fin n ≃ K)
    (u : Results F Y) (i : V) := (get e u (M.site i)).2

end Meaning

end

/-! Joint correctness of the two passes. The two sets of child handles form one physical assignment with a regular test matrix. -/
namespace Meaning
variable {u : Results F Y} (a : M.Given x r U W e y t g f)
  (h : Solved x r E y t g f u)

include a h

theorem Given.rows (i : Fin x.n) : M.Result x U i.val (e (.inl i)) (u.1 i.val) := by
  obtain ⟨z,b,v⟩ := h.left _ i.isLt
  rw [v]
  exact (a.left i z b).2

theorem Given.cols (i : Fin x.n) : M.Result r W i.val (e (.inr i)) (u.2 i.val) := by
  obtain ⟨z,b,v⟩ := h.right _ (i.isLt.trans_eq a.dim.symm)
  rw [v]
  exact (a.right i z b).2

theorem Given.genuine (i : V) : M.actual i (M.returned e u i) := by
  obtain ⟨k,m⟩ := e.surjective (M.site i)
  rw [returned,get,← m,e.symm_apply_apply]
  cases k with
  | inl j => exact (a.rows h j).1 i m.symm
  | inr j => exact (a.cols h j).1 i m.symm

theorem Given.shows : Shows x r U W e u.1 u.2 (M.vector (M.returned e u)) := by
  constructor
  · intro i
    apply (a.rows h i).2
    intro k m
    rw [returned,get,m,e.symm_apply_apply]
    rfl
  · intro i
    apply (a.cols h i).2
    intro k m
    rw [returned,get,m,e.symm_apply_apply]
    rfl

theorem Given.regular [Fintype K] [DecidableEq K] (p : Display x r U W A E) :
    Regular (A.table (M.vector (M.returned e u))) :=
  (p.regular (a.shows h)).mpr h.unit

end Meaning

end

end

/-! Interpret the selected children at an internal node or at the root. The output of each child records an explicit payload, so the physical product refers to the returned choices. -/
section

structure Channels (F Y V : Type) [Field F] (N : ℕ) where
  p : Fin N → ℤ
  s : Fin N → ℤ
  pin : V → Fin N
  area : V → Set (Fin N)
  price : V → ℤ
  side : V → ℤ
  member : V → Y → FamilyOut F (Fin N)

variable {V H : Type} [DecidableEq V]
namespace Channels
variable {c : Channels F Y V N} {u : V → Bundle F Y}

def correct (c : Channels F Y V N) (i : V) (r : Bundle F Y) :=
  Recover.Graded (c.member i r.2.2) c.p c.s (c.pin i) (c.area i)
    (c.price i) (c.side i) r.1 (atN N r.2.1)

def vec (c : Channels F Y V N) (u : V → Bundle F Y) (j : V × Bool) : Fin N → F :=
  if j.2 then atN N (u j.1).2.1 else axis F (c.pin j.1)

def scalar (u : V → Bundle F Y) (i : V) := (u i).1

def internal (c : Channels F Y V N) : Meaning F Y V (Gates V) (Space F (Fin N) V) where
  site := ⟨fun i => some (some (i,true)),by intro i j; simp⟩
  actual := c.correct
  vector u := arm (scalar u) (c.vec u)

def outer (c : Channels F Y V N) : Meaning F Y V (V × Bool) (Body F (Fin N) V) where
  site := ⟨fun i => (i,true),by intro i j; simp⟩
  actual := c.correct
  vector u := seat (scalar u) (c.vec u)

omit [DecidableEq V] in
theorem joined {Q : H → FamilyOut F (Fin N)} {a : V → H}
    (l : ∀ i, Q (a i) = c.member i (u i).2.2) (v : ∀ i, c.correct i (u i)) :
    Resolved Q a (scalar u) (c.vec u) := by
  apply resolved c.pin (fun _ => rfl)
  intro i
  rw [l]
  obtain ⟨x,b,h,g⟩ := (v i).actual
  exact ⟨_,_,x,b,h,g⟩

variable [Fintype V]

omit [Fintype V] in
theorem inside {i : V} (t : c.correct i (u i)) (U : Mem (Space F (Fin N) V))
    (r : c.p (c.pin i)+c.price i=0 ∧ c.s (c.pin i)+c.side i=0 →
      U j = addGates (token F (Fin N) i)) :
    c.internal.vector u (c.internal.site i) =
      (u i).1 • U j + (addGates.comp inject) (atN N (u i).2.1) := by
  change arm (scalar u) (c.vec u) (some (some (i,true))) = _
  rw [directionAt]
  by_cases e : (u i).1 = 0
  · unfold scalar
    rw [e,zero_smul,zero_smul]
    rfl
  rw [r (t.zero e)]
  rfl

omit [Fintype V] in
theorem outside {i : V} (t : c.correct i (u i)) (U : Mem (Body F (Fin N) V))
    (r : c.p (c.pin i)+c.price i=0 ∧ c.s (c.pin i)+c.side i=0 →
      U j = token F (Fin N) i) :
    c.outer.vector u (c.outer.site i) =
      (u i).1 • U j + inject (atN N (u i).2.1) := by
  change seat (scalar u) (c.vec u) (i,true) = _
  rw [flexible]
  by_cases e : (u i).1 = 0
  · unfold scalar
    rw [e,zero_smul,zero_smul]
    rfl
  rw [r (t.zero e)]
  rfl

end Channels

end

/-! Gluing the paid substitution result to the odd inverse column. The supplied family can already be restricted by the returned IDs. -/
section
variable {V H : Type} [DecidableEq V]
namespace Channels
variable {c : Channels F Y V N} {u : V → Bundle F Y}
variable [DecidableEq F] [Fintype V] {r : Pool F} {E : Grid F}
  {y t : Y} {g f : Child F Y} {o : Results F Y} {Q : H → FamilyOut F (Fin N)}
  {a : V → H} {A : Form F (Fin N → F)}
variable {I : Type} [Fintype I] {D : Family F (Fin N) I}
  {R : Hubs D H} {G : R.Resolution} {k : H}
  {U W : Mem (Space F (Fin N) V)} {e : Fin x.n ⊕ Fin x.n ≃ Gates V}
  {pin : Fin N} {z b : Fin N → F}

theorem branch_test
    (q : c.internal.Given x r U W e y t g f) (s : Solved x r E y t g f o)
    (m : Display x r U W (Recover.combined (matrixForm D.form) (G.row k) z) E) :
    let B := c.internal.returned e o
    Test (Cofactor.merged (matrixForm D.form) (scalar B) (c.vec B))
      (Cofactor.project (c.vec B) (G.row k)) (Cofactor.project (c.vec B) z) 0 :=
  (Recover.test _ _ _ _ _).mp (q.regular s m)

theorem branch_shot
    (q : c.internal.Given x r U W e y t g f) (s : Solved x r E y t g f o)
    (m : Display x r U W (Recover.combined (matrixForm D.form) (G.row k) z) E)
    (h : Function.Injective a) (p : ∀ i, G.together k (a i)) (d : z pin = 0)
    (l : ∀ i, Q (a i) = c.member i (c.internal.returned e o i).2.2) :
    let B := c.internal.returned e o
    let v := Cofactor.up (matrixForm D.form) (scalar B) (c.vec B) (G.row k) z
    Shot (parent G k pin b A Q) pin z (v none) (clear pin (v ∘ some)) := by
  have r := joined l (q.genuine s)
  exact r.report h p d (branch_test q s m)

end Channels
end

end Pool

end NR53.Substitute
