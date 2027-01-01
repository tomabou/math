import UCore
import AuxReduce

/-! # Uniform representation of auxiliary scalars

A scalar in F(t) is represented by two blocks of b+1 addresses. A proof
that the addresses represent a value is separate from the controller.
Constant and grid inputs are address views containing only one possibly
nonzero entry per polynomial.
-/

set_option autoImplicit false
namespace SymbolicRank.Uniform

abbrev Coeffs (b : ℕ) := Fin (b+1) → Slot

structure Representation (b : ℕ) where
  num : Coeffs b
  den : Coeffs b

namespace Representation

def monomial (b n : ℕ) (x : Slot) : Coeffs b :=
  fun i => if i.val = n then x else 0

def constant (b : ℕ) (x : Slot) : Representation b :=
  ⟨monomial b 0 x, monomial b 0 1⟩

def zero (b : ℕ) : Representation b := constant b 0
def one (b : ℕ) : Representation b := constant b 1

def pow (b n : ℕ) : Representation b := ⟨monomial b n 1, monomial b 0 1⟩
def gen (b : ℕ) : Representation b := pow b 1

end Representation

variable {F : Type} [Field F] {s t : Tape F} {b : ℕ}
    {x y : Representation b} {u v : Aux F}
    {p : Coeffs b} {P : Polynomial F}

namespace Tape

structure Pol (s : Tape F) (p : Coeffs b) (P : Polynomial F) : Prop where
  wire : ∀ i, s.valid (p i) ∧ s.read (p i) = P.coeff i
  deg : P.natDegree ≤ b

theorem Pol.use (h : s.Pol p P) (st : s ≤ t) : t.Pol p P := by
  refine ⟨?_,h.deg⟩
  intro i
  obtain ⟨mem,eq⟩ := st _ (h.wire i).1
  exact ⟨mem,eq.trans (h.wire i).2⟩

theorem Pol.one (s : Tape F) (b : ℕ) : s.Pol (Representation.monomial b 0 1) 1 := by
  refine ⟨?_,by simp⟩
  intro i
  rw [Representation.monomial,Polynomial.coeff_one]
  split <;> exact ⟨trivial,rfl⟩

def Rep (s : Tape F) (x : Representation b) (u : Aux F) : Prop :=
  ∃ P Q : Polynomial F, s.Pol x.num P ∧ s.Pol x.den Q ∧ Q ≠ 0 ∧
    u = algebraMap (Polynomial F) (Aux F) P / algebraMap (Polynomial F) (Aux F) Q

theorem Rep.use (a : s.Rep x u) (st : s ≤ t) : t.Rep x u := by
  obtain ⟨P,Q,n,d,nz,eq⟩ := a
  exact ⟨P,Q,n.use st,d.use st,nz,eq⟩

theorem Rep.congr (a : s.Rep x u) (eq : u = v) : s.Rep x v := eq ▸ a

theorem Rep.bound (a : s.Rep x u) : ht u ≤ b := by
  obtain ⟨P,Q,n,d,nz,eq⟩ := a
  exact aux_ht_le_iff.mpr ⟨P,Q,nz,eq,n.deg,d.deg⟩

theorem Rep.read (b : ℕ) {a : Slot} (h : s.valid a) :
    s.Rep (Representation.constant b a) (constants F (s.read a)) := by
  refine ⟨Polynomial.C (s.read a),1,⟨?_,by simp⟩,Pol.one s b,one_ne_zero,?_⟩
  · intro i
    simp only [Representation.constant,Representation.monomial,Polynomial.coeff_C]
    split
    · exact ⟨h,rfl⟩
    · exact ⟨trivial,rfl⟩
  · rw [map_one,div_one]
    rfl

theorem Rep.constant [Height F] (b : ℕ) {a : Slot} {z : F} {c : ℕ} (h : s.Val a z c) :
    s.Rep (Representation.constant b a) (constants F z) :=
  (Rep.read b h.valid).congr (congrArg (constants F) h.eq)

theorem Rep.zero (s : Tape F) (b : ℕ) : s.Rep (Representation.zero b) 0 :=
  (Rep.read (s := s) (a := 0) b trivial).congr (map_zero (constants F))

theorem Rep.one (s : Tape F) (b : ℕ) : s.Rep (Representation.one b) 1 :=
  (Rep.read (s := s) (a := 1) b trivial).congr (map_one (constants F))

theorem Rep.pow (s : Tape F) {n : ℕ} (h : n ≤ b) :
    s.Rep (Representation.pow b n) (auxGen F ^ n) := by
  refine ⟨Polynomial.X ^ n,1,⟨?_,(Polynomial.natDegree_X_pow _).le.trans h⟩,
    Pol.one s b,one_ne_zero,?_⟩
  · intro i
    simp only [Representation.pow,Representation.monomial,Polynomial.coeff_X_pow]
    split <;> exact ⟨trivial,rfl⟩
  · rw [auxGen,map_one,div_one,map_pow]

theorem Rep.gen (s : Tape F) (h : 1 ≤ b) : s.Rep (Representation.gen b) (auxGen F) :=
  (Rep.pow s h).congr (pow_one _)

variable [Height F]

theorem Val.flatHeight {a : Slot} {z : F} {c : ℕ} (h : s.Val a z c)
    (flat : ∀ z : F, ht z = 0) : s.Val a z 0 :=
  ⟨h.valid,h.eq,(flat z).le⟩

theorem Pol.vec (a : s.Pol p P) (flat : ∀ z : F, ht z = 0) :
    s.Vec p (fun i => P.coeff i) 0 :=
  fun i => ⟨(a.wire i).1,(a.wire i).2,(flat _).le⟩

theorem Pol.ofVec {h : ℕ} (a : s.Vec p (fun i => P.coeff i) h) (deg : P.natDegree ≤ b) :
    s.Pol p P := ⟨fun i => ⟨(a i).valid,(a i).eq⟩,deg⟩

end Tape

variable [Height F] [DecidableEq F] {α : Type}

/-- For a base-field operation count, the height supplied to the base
interpreter can be identically zero. This makes no bit-cost assertion. -/
theorem Job.peak_flat (p : Job α) (s : Tape F) (flat : ∀ z : F, ht z = 0) :
    (p.run s).peak = 0 := by
  induction p generalizing s with
  | ret => rfl
  | gate _ _ _ _ ih | test _ _ ih | advance _ ih =>
    rw [Job.run]
    simp [Outcome.before,ih,flat]

theorem Checks.flatHeight {p : Job α} {c H : ℕ} {post : Tape F → α → Prop}
    (a : Checks s p c H post) (flat : ∀ z : F, ht z = 0) : Checks s p c 0 post :=
  ⟨a.safe,a.cost,(p.peak_flat s flat).le,a.post⟩

end SymbolicRank.Uniform
