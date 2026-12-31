import Rank2.Forest.Products
import Rank2.Fast.Contract

/-!
# Activation and simultaneous preservation of the old edge orientations

A single use of the degree-two nonroot algorithm suffices. The two
coordinates per vertex and the two orientations towards its parent are
the only tests. Even an excluded component keeps valid propagation ratios.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Activation
open Internal Fast

variable {K : Type} [Field K] {m : ℕ}

def quad (x y z : K) : Fin 3 → K := fun i =>
  if i = 0 then x else if i = 1 then y else z

theorem value_quad (x y z a : K) :
    value (quad x y z) a = x + y*a + z*a^2 := by
  simp [value,quad,Fin.sum_univ_succ]
  ring

def coeff (p q : Vec K) (A : Box2 K) (u v : Vec K) :=
  quad (wedge p (A*u)) (wedge q (A*u) + wedge p (A*v)) (wedge q (A*v))

theorem value_coeff (p q : Vec K) (A : Box2 K) (u v : Vec K) (x : K) :
    value (coeff p q A u v) x = wedge (p + x • q) (A * (u + x • v)) := by
  have he (a b c : Vec K) : wedge (a+b) c = wedge a c + wedge b c := by
    simp only [wedge,perp_add,Matrix.add_mul,Matrix.add_apply]
  simp only [coeff,value_quad,Matrix.mul_add,Matrix.mul_smul,he,wedge_add,smul_wedge,wedge_smul]
  ring

variable {p : Fin m → Fin m} {C : Mid m K} {b d : Right m K} {x : K}
    {B : Support m} {T : Tree B}

def conditions (p : Fin m → Fin m) (C : Mid m K) (b d : Right m K) (i : Fin m)
    (j : Fin 4) : Fin 3 → K :=
  if j = 0 then quad (b (i,0) ()) (d (i,0) ()) 0
  else if j = 1 then quad (b (i,1) ()) (d (i,1) ()) 0
  else if j = 2 then coeff (col b i) (col d i) (block C i (p i)) (col b (p i)) (col d (p i))
  else coeff (col b (p i)) (col d (p i)) (block C (p i) i) (col b i) (col d i)

def Sweep (p : Fin m → Fin m) (C : Mid m K) (b d : Right m K) (x : K) :=
  ∀ i j, (∃ y, value (conditions p C b d i j) y ≠ 0) → value (conditions p C b d i j) x ≠ 0

theorem eval_up (p : Fin m → Fin m) (C : Mid m K) (b d : Right m K) (i : Fin m) (x : K) :
    value (conditions p C b d i 2) x = orient C (b + x • d) i (p i) := by
  simp [conditions,value_coeff]
  rfl

theorem eval_down (p : Fin m → Fin m) (C : Mid m K) (b d : Right m K) (i : Fin m) (x : K) :
    value (conditions p C b d i 3) x = orient C (b + x • d) (p i) i := by
  simp [conditions,value_coeff]
  rfl

theorem Sweep.oriented (h : Sweep p C b d x) (ho : T.Oriented C b)
    (hp : ∀ i, B i = true → p i = T.parent i) : T.Oriented C (b+x • d) := by
  intro i hi hn
  obtain ⟨h₁,h₂⟩ := ho i hi hn
  rw [← hp i hi,← eval_down,← eval_up]
  exact ⟨h i 3 ⟨0,by simpa only [eval_down,hp i hi,zero_smul,add_zero] using h₁⟩,
    h i 2 ⟨0,by simpa only [eval_up,hp i hi,zero_smul,add_zero] using h₂⟩⟩

theorem Sweep.nonzero (h : Sweep p C b d x) {i : Fin m}
    (hb : col b i ≠ 0 ∨ col d i ≠ 0) : col (b+x • d) i ≠ 0 := by
  have e (j : Fin 2) (hj : b (i,j) () ≠ 0 ∨ d (i,j) () ≠ 0) :
      (b+x • d) (i,j) () ≠ 0 := by
    let k : Fin 4 := if j = 0 then 0 else 1
    have he (y : K) : value (conditions p C b d i k) y = b (i,j) () + y * d (i,j) () := by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
        simp [k,conditions,value_quad,mul_comm]
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,← he]
    apply h
    by_cases hz : b (i,j) () = 0
    · exact ⟨1,by simpa only [he,hz,zero_add,one_mul] using hj.resolve_left (not_not.mpr hz)⟩
    · exact ⟨0,by simpa only [he,zero_mul,add_zero] using hz⟩
  intro hz
  rcases hb with h|h
  · obtain ⟨j,hj⟩ := vec_pivot h
    exact e j (Or.inl hj) (congrArg (fun z : Vec K => z j ()) hz)
  · obtain ⟨j,hj⟩ := vec_pivot h
    exact e j (Or.inr hj) (congrArg (fun z : Vec K => z j ()) hz)

end Rank2.Forest.Activation
