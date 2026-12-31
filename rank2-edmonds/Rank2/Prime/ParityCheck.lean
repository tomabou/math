import Rank2.Prime.ParityStart
import Rank2.Prime.ParityBasic

/-! Check the special structure in quadratic time before using it. This makes
the postprocessor's bound unconditional even for inputs outside the class. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Code Run Internal Pencil Primal

variable {n p m r : ℕ} {K L : Type} [Field K] [Field L]
    {a : Data n n m K} {s : Support m} {x : Fin m → K}
    {y : Primal.Report n n m} [DecidableEq K] {g : Gauge K}
    {N w t C G b h d : ℕ}

omit [DecidableEq K] in
theorem form_iff :
    Form a ↔ (∀ i : Fin n × Fin n, a.1 i.1 i.2 = 0) ∧
      (∀ i : Fin m × Fin n, a.2.2 i.1 0 i.2 - a.2.1 i.1 i.2 1 = 0 ∧
        a.2.2 i.1 1 i.2 + a.2.1 i.1 i.2 0 = 0) := by
  have he (i : Fin m) (k : Fin 2) (j : Fin n) :
      (skew (1 : Fin m → K) * (u a)ᵀ) (i,k) j =
        if k = 0 then a.2.1 i j 1 else -a.2.1 i j 0 := by
    change (skew (1 : Fin m → K) *ᵥ (fun z => (u a)ᵀ z j)) (i,k) = _
    simp [skew_vec,u]
  constructor
  · rintro ⟨hz,hv⟩
    refine ⟨fun i => congrArg (fun M : Matrix (Fin n) (Fin n) K => M i.1 i.2) hz,
      fun i => ?_⟩
    change v a (i.1,0) i.2 - _ = 0 ∧ v a (i.1,1) i.2 + _ = 0
    simp [hv,he]
  · rintro ⟨hz,hv⟩
    refine ⟨?_,?_⟩
    · ext i j : 1
      exact hz (i,j)
    · ext ⟨i,k⟩ j : 1
      rw [he]
      fin_cases k
      · exact sub_eq_zero.mp (hv (i,j)).1
      · exact eq_neg_of_add_eq_zero_left (hv (i,j)).2

def checkPair (i : Fin m × Fin n) : Code (Data n n m) Flag :=
  let x := Code.atIdx (.seq .snd .fst) i.1
  let y := Code.atIdx (.seq .snd .snd) i.1
  Frag.both (.isZero (.sub (.get y 0 i.2) (.get x i.2 1)))
    (.isZero (.add (.get y 1 i.2) (.get x i.2 0)))

def check (n m : ℕ) : Code (Data n n m) Flag :=
  Frag.both (Frag.every (fun i : Fin n × Fin n => .isZero (.get .fst i.1 i.2)))
    (Frag.every checkPair)

theorem check_ok (ha : InputBound g b a) (hn : 0 < N) (hi : n ≤ N) (hm : m ≤ N) :
    ∃ f, Meets ((check n m).run (height g) a) f (48*(N*N)) (2*b+3) ∧
      (f = true ↔ Form a) := by
  have hz (i : Fin n × Fin n) :
      Cost g (.get .fst i.1 i.2 : Code (Data n n m) Scalar) a (a.1 i.1 i.2) 4 b :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha.1 i.1 i.2⟩
  have hx (i : Fin m × Fin n) (k : Fin 2) :
      Cost g (.get (.atIdx (.seq .snd .fst) i.1) i.2 k : Code (Data n n m) Scalar)
        a (a.2.1 i.1 i.2 k) 6 b :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha.2.1 i.2 (i.1,k)⟩
  have hy (i : Fin m × Fin n) (k : Fin 2) :
      Cost g (.get (.atIdx (.seq .snd .snd) i.1) k i.2 : Code (Data n n m) Scalar)
        a (a.2.2 i.1 k i.2) 6 b :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha.2.2 (i.1,k) i.2⟩
  obtain ⟨f,hf,h₀⟩ := Cost.every fun i => (hz i).test
  obtain ⟨k,hk,h₁⟩ := Cost.every fun i => ((hy i 0).sub (hx i 1)).test.conjunction
    ((hy i 1).add (hx i 0)).test
  refine ⟨f && k,(hf.conjunction hk).run.weaken ?_ (by omega),?_⟩
  · simp only [Fintype.card_prod,Fintype.card_fin]
    have h₃ := Nat.mul_le_mul hi hi
    have h₄ := Nat.mul_le_mul hm hi
    have h₅ := Nat.mul_pos hn hn
    omega
  · simp only [Bool.and_eq_true,h₀,h₁,decide_eq_true_eq,form_iff]

end Rank2.Parity

