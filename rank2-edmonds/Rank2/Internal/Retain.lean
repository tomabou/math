import Rank2.Internal.Marks

/-! Certification of an update by finitely many polynomial marks.
The integer bound is a closed expression independent of the instance. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m : ℕ} {K : Type} [Field K] {W Z T : Cells m K}
    {i j p q : Fin m} {v : Bool}

/-- Each conditional test transfers backwards from the new table. -/
structure Retain (W Z : Cells m K) (i j p q : Fin m) : Prop where
  pure : Pure (Z i j) → Pure (W i j)
  reverse : Z j i = (Z i j).adjugate → W j i = (W i j).adjugate
  same : Z i j = Z p q → W i j = W p q
  spectrum : Spectrum (Z i j) (diag (Z p q)) (diag (Z q p)) →
    Spectrum (W i j) (diag (W p q)) (diag (W q p))

theorem retain_refl (W : Cells m K) (i j p q : Fin m) : Retain W W i j p q :=
  ⟨id,id,id,id⟩

theorem Retain.trans (h : Retain W Z i j p q) (g : Retain Z T i j p q) :
    Retain W T i j p q :=
  ⟨h.pure ∘ g.pure,h.reverse ∘ g.reverse,h.same ∘ g.same,h.spectrum ∘ g.spectrum⟩

theorem Retain.color (h : Retain W Z i j p q)
    (hp : Proper (W i j) (W j i)) (hc : Color W v i j) : Color Z v i j := by
  cases v
  · exact fun he => hc (h.reverse he)
  · exact fun he => hc.nonscalar hp (h.pure he.1)

namespace Flash
open SquareF

abbrev Mark := Unit ⊕ Fin 5 ⊕ Fin 5 ⊕ Cond

def mark : Mark → P
  | .inl _ => y
  | .inr (.inl i) => SquareF.det (side i 0)
  | .inr (.inr (.inl j)) => SquareF.det (side 0 j)
  | .inr (.inr (.inr c)) => condition c

def limit : ℕ := Finset.univ.sup fun i => (mark i).bound

theorem bound (i : Mark) : (mark i).bound ≤ limit :=
  Finset.le_sup (f := fun i => (mark i).bound) (Finset.mem_univ i)

def nTests := Fintype.card Mark * limit

variable [DecidableEq K] {A B : Cells 5 K} {u α β t : K} {H : Data K}

def Kept (H : Data K) (u t : K) : Prop :=
  ∀ i, (mark i).atValue H u ≠ 0 → (mark i).atValue H t ≠ 0

theorem guard (H : Data K) (u : K) : Guard (Kept H u) nTests :=
  Guard.every (a := fun i t => (mark i).atValue H u ≠ 0 → (mark i).atValue H t ≠ 0)
    (fun i => Guard.preserve (((mark i).degree_le H).trans (bound i)) u)

theorem Kept.pole (h : Kept (data u α β A) u t) : 1-β*(t-u) ≠ 0 := by
  have he := h (.inl ())
  simpa only [mark,ev_y,sub_self,mul_zero,sub_zero,ne_eq,one_ne_zero,not_false_eq_true,
    true_implies] using he

theorem Kept.clean (h : Kept (data u α β A) u t) (i j : Fin 5) : Clean (data u α β A) t i j :=
  ⟨h (.inr (.inl i)) (by rw [mark,start_side]; exact one_ne_zero),
   h (.inr (.inr (.inl j))) (by rw [mark,start_side]; exact one_ne_zero)⟩

theorem Kept.inc (h : Kept (data u α β A) u t) (i : Fin 5) :
    (tilt (lval u α β t) (A i 0)).det ≠ 0 := by
  have he := (h.clean i i).1
  rw [ev_det,ev_side h.pole,Matrix.det_smul] at he
  exact right_ne_zero_of_mul he

theorem Kept.out (h : Kept (data u α β A) u t) (i : Fin 5) :
    (tilt (lval u α β t) (A 0 i)).det ≠ 0 := by
  have he := (h.clean i i).2
  rw [ev_det,ev_side h.pole,Matrix.det_smul] at he
  exact right_ne_zero_of_mul he

theorem Kept.back (h : Kept (data u α β A) u t)
    (hs : ∀ i j, Step A B 0 (lval u α β t) i j) (c : Cond) :
    goal B c → goal A c := by
  rw [← condition_spec (start u α β A), ← condition_spec
    (fun i j => represent h.pole (h.clean i j) (hs i j))]
  exact not_imp_not.mp (h (.inr (.inr (.inr c))))

theorem Kept.retain (h : Kept (data u α β A) u t)
    (hs : ∀ i j, Step A B 0 (lval u α β t) i j) : Retain A B 1 2 3 4 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro he
    refine ⟨diag (A 1 2),?_⟩
    ext p q
    exact h.back hs (.inl (p,q)) (congrFun (congrFun he.eq p) q)
  · intro he
    ext p q
    exact h.back hs (.inr (.inl (p,q))) (congrFun (congrFun he p) q)
  · intro he
    ext p q
    exact h.back hs (.inr (.inr (.inl (p,q)))) (congrFun (congrFun he p) q)
  · intro he
    exact ⟨h.back hs (.inr (.inr (.inr true))) he.trace,
      h.back hs (.inr (.inr (.inr false))) he.det⟩

end Flash
end Rank2.Internal.Star
