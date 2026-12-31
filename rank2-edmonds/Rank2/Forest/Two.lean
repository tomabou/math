import Rank2.Internal.Ports

/-! Elementary two-dimensional algebra for forest edges and exterior witnesses.
Everything below is valid also over a field of characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest

abbrev Vec (K : Type) := Matrix (Fin 2) Unit K
abbrev Cov (K : Type) := Matrix Unit (Fin 2) K
abbrev Box2 (K : Type) := Matrix (Fin 2) (Fin 2) K

variable {K : Type} [Field K] {a : Cov K} {b c : Vec K} {x y : K}

def perp (b : Vec K) : Cov K := Matrix.of fun _ j => if j = 0 then -b 1 () else b 0 ()

def dual (a : Cov K) : Vec K := Matrix.of fun i _ => if i = 0 then a () 1 else -a () 0

def wedge (b c : Vec K) := (perp b * c) () ()

@[simp] theorem perp_first (b : Vec K) : perp b () 0 = -b 1 () := rfl
@[simp] theorem perp_second (b : Vec K) : perp b () 1 = b 0 () := rfl
@[simp] theorem dual_first (a : Cov K) : dual a 0 () = a () 1 := rfl
@[simp] theorem dual_second (a : Cov K) : dual a 1 () = -a () 0 := rfl

theorem wedge_formula (b c : Vec K) :
    wedge b c = b 0 () * c 1 () - b 1 () * c 0 () := by
  simp [wedge, Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem perp_smul (x : K) (b : Vec K) : perp (x • b) = x • perp b := by
  ext u j
  cases u
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp

theorem perp_add (b c : Vec K) : perp (b+c) = perp b + perp c := by
  ext u j
  cases u
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [add_comm]

@[simp] theorem perp_dual (a : Cov K) : perp (dual a) = a := by
  ext u j
  cases u
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp

@[simp] theorem dual_perp (b : Vec K) : dual (perp b) = b := by
  ext i u
  cases u
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp

@[simp] theorem dual_zero : dual (0 : Cov K) = 0 := by
  ext i u
  simp [dual]

@[simp] theorem perp_zero : perp (0 : Vec K) = 0 := by
  ext u j
  simp [perp]

theorem perp_ne (hb : b ≠ 0) : perp b ≠ 0 := by
  intro he
  exact hb (by rw [← dual_perp b,he,dual_zero])

theorem dual_ne (ha : a ≠ 0) : dual a ≠ 0 := by
  intro he
  exact ha (by rw [← perp_dual a,he,perp_zero])

@[simp] theorem wedge_self (b : Vec K) : wedge b b = 0 := by
  rw [wedge_formula,mul_comm,sub_self]

@[simp] theorem wedge_zero (b : Vec K) : wedge b 0 = 0 := by
  simp [wedge]

@[simp] theorem zero_wedge (b : Vec K) : wedge 0 b = 0 := by
  simp [wedge]

theorem wedge_swap (b c : Vec K) : wedge b c = -wedge c b := by
  rw [wedge_formula,wedge_formula]
  ring

theorem wedge_add (b c d : Vec K) : wedge b (c+d) = wedge b c + wedge b d := by
  simp only [wedge,Matrix.mul_add,Matrix.add_apply]

theorem wedge_sub (b c d : Vec K) : wedge b (c-d) = wedge b c - wedge b d := by
  simp only [wedge,Matrix.mul_sub,Matrix.sub_apply]

theorem wedge_smul (x : K) (b c : Vec K) : wedge b (x • c) = x * wedge b c := by
  simp [wedge,Matrix.mul_smul]

theorem smul_wedge (x : K) (b c : Vec K) : wedge (x • b) c = x * wedge b c := by
  rw [wedge_swap,wedge_smul,wedge_swap c]
  ring

theorem vec_pivot (hb : b ≠ 0) : ∃ i, b i () ≠ 0 := by
  by_contra! he
  exact hb (Matrix.ext fun i _ => he i)

theorem cross_eq (h : wedge b c = 0) (i j : Fin 2) :
    c i () * b j () = c j () * b i () := by
  rw [wedge_formula,sub_eq_zero] at h
  rw [mul_comm, mul_comm (c j ())]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rfl
  · exact h.symm
  · exact h
  · rfl

theorem parallel_at {i : Fin 2} (hb : b i () ≠ 0) (h : wedge b c = 0) :
    c = (c i () / b i ()) • b := by
  ext j u
  rw [Matrix.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hb]
  exact cross_eq h j i

theorem parallel (hb : b ≠ 0) : wedge b c = 0 ↔ ∃ x : K, c = x • b := by
  constructor
  · obtain ⟨i,hi⟩ := vec_pivot hb
    exact fun h => ⟨_,parallel_at hi h⟩
  · rintro ⟨x,rfl⟩
    rw [wedge_smul,wedge_self,mul_zero]

theorem kernel (hb : b ≠ 0) :
    (a * b) () () = 0 ↔ ∃ x : K, a = x • perp b := by
  constructor
  · intro h
    have h' : wedge b (dual a) = 0 := by
      rw [wedge_swap,wedge,perp_dual,h,neg_zero]
    obtain ⟨x,hx⟩ := (parallel hb).mp h'
    exact ⟨x, by rw [← perp_dual a,hx,perp_smul]⟩
  · rintro ⟨x,rfl⟩
    rw [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,← wedge,wedge_self,mul_zero]

theorem kernel_ne (ha : a ≠ 0) (hb : b ≠ 0) (h : (a * b) () () = 0) :
    ∃ x : K, x ≠ 0 ∧ a = x • perp b := by
  obtain ⟨x,hx⟩ := (kernel hb).mp h
  exact ⟨x,fun e => ha (by rw [hx,e,zero_smul]),hx⟩

theorem same_kernel (ha : a ≠ 0) (hb : b ≠ 0) (h : (a * b) () () = 0) :
    (a * c) () () = 0 ↔ wedge b c = 0 := by
  obtain ⟨x,hx,rfl⟩ := kernel_ne ha hb h
  rw [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,← wedge,mul_eq_zero]
  simp [hx]

theorem scale_unique (hb : b ≠ 0) (h : x • b = y • b) : x = y := by
  obtain ⟨i,hi⟩ := vec_pivot hb
  exact mul_right_cancel₀ hi (congrArg (fun v : Vec K => v i ()) h)

end Rank2.Forest
