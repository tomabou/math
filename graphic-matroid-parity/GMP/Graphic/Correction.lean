import GMP.Graphic.Landing
import GMP.Graphic.Simultaneous

/-!
# Formula F4 for an arbitrary number of restrictions

An entrywise decomposition at the branching node and along the route
gives a correction supported on at most two original positions. There
is one explicit formula regardless of how many shells occur on the route.
The private probe has a one-coordinate formula.
-/

namespace GMP.Graphic.Shell

open Matrix Finset

variable {A : Type} [Fintype A] [DecidableEq A]
variable {H K : Shell A} {e : A} {f : ℤ} {h : Vec A} {v : Vec H.I} {q : Candidate A}

/-- Entrywise certificate for passing the probe into a same-height child. -/
structure Pass (H K : Shell A) (e : A) (f : ℤ) (h : Vec A) (q : Candidate A) where
  a : Step H K e
  keeps : ∀ c x, q = some (c,x) → a.inside c
  rest : List (Vec H.I)
  off : ∀ x ∈ rest, H.Omit f h x
  split : H.Equivalent f (h ᵥ* H.rep) (((h ᵥ* K.rep) ᵥ* a.R) + rest.sum)

omit [DecidableEq A] in
theorem Pass.eval (p : Pass H K e f h q) (n : H.Normal e f v) (reader : K.ReadsLow e)
    (child : h ⬝ᵥ K.out (p.a.down v) = contribution h (K.out (p.a.down v)) q) :
    h ⬝ᵥ H.out v = contribution h (H.out v) q := by
  have low := p.a.reads reader
  have lo := n.low low
  have left := list_eval (v := v) p.rest (fun i hi => (p.off i hi).eval n low)
  calc
    _ = h ⬝ᵥ K.out (p.a.down v) := by
      rw [out,out,dotProduct_mulVec,p.split.eval n.valid lo,add_dotProduct,left,add_zero,
        ← dotProduct_mulVec,← dotProduct_mulVec]
      rfl
    _ = _ := by
      rw [child]
      cases q with
      | none => rfl
      | some pair =>
        obtain ⟨c,x⟩ := pair
        have hb := p.a.occupied.trans (p.a.same.trans_lt n.above)
        rw [contribution,contribution,p.a.original hb lo (p.keeps c x rfl)]

/-- The chain certificate only uses linear forms, grade checks and
the folded matching. It does not store the desired probe identity. -/
inductive Calculation (e : A) (f : ℤ) (h : Vec A) : Shell A → Candidate A → Prop where
  | stop {H : Shell A} (low : H.ReadsLow e) (L : H.Landing e f h) :
      Calculation e f h H L.result
  | next {H K : Shell A} {q : Candidate A} (p : Pass H K e f h q)
      (tail : Calculation e f h K q) : Calculation e f h H q

theorem Calculation.low (p : Calculation e f h H q) : H.ReadsLow e := by
  induction p with
  | stop r => exact r
  | next a _ ih => exact a.a.reads ih

theorem Calculation.normalized (p : Calculation e f h H q) (n : H.Normal e f v) :
    h ⬝ᵥ H.out v = contribution h (H.out v) q := by
  induction p with
  | stop r L => exact L.eval n r
  | next a tail ih => exact a.eval n tail.low (ih (a.a.move n tail.low))

theorem Calculation.formula (p : Calculation e f h H q)
    (one : H.beta e = 1) (hf : H.t < f) (ok : H.Valid f v) :
    h ⬝ᵥ H.out v = (h ⬝ᵥ H.beta) * H.out v e +
        contribution h (H.out v - H.out v e • H.beta) q := by
  have reader : H.Reader e := ⟨one, p.low⟩
  have eq := p.normalized (reader.adjust hf ok)
  rw [adjust,out_sub,dotProduct_sub,dotProduct_smul,smul_eq_mul,mul_comm (H.out v e)] at eq
  exact sub_eq_iff_eq_add'.mp eq

/-- The explicit two-term formula in original coordinates. -/
theorem Calculation.F4 {c : A} {x : Vec A} (p : Calculation e f h H (some (c,x)))
    (one : H.beta e = 1) (hf : H.t < f) (ok : H.Valid f v) :
    h ⬝ᵥ H.out v = (h ⬝ᵥ H.beta) * H.out v e +
        (h ⬝ᵥ x) * (H.out v c + H.beta c * H.out v e) := by
  rw [p.formula one hf ok,contribution,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      sub_eq_add_neg,CharTwo.neg_eq,mul_comm (H.out v e)]

def short (H : Shell A) (e : A) (h : Vec A) : Candidate A → Vec A
  | none => (h ⬝ᵥ H.beta) • Pi.single e 1
  | some (c,x) =>
      ((h ⬝ᵥ H.beta) + (h ⬝ᵥ x) * H.beta c) • Pi.single e 1 +
        (h ⬝ᵥ x) • Pi.single c 1

theorem Calculation.dot (p : Calculation e f h H q)
    (one : H.beta e = 1) (hf : H.t < f) (ok : H.Valid f v) :
    h ⬝ᵥ H.out v = H.short e h q ⬝ᵥ H.out v := by
  cases q with
  | none =>
    rw [p.formula one hf ok]
    simp [contribution,short,smul_dotProduct]
  | some pr =>
    obtain ⟨c,x⟩ := pr
    rw [p.F4 one hf ok,short,add_dotProduct,smul_dotProduct,smul_dotProduct,
      single_dotProduct,single_dotProduct,one_mul,one_mul,smul_eq_mul,smul_eq_mul]
    ring

theorem short_support (H : Shell A) (e : A) (h : Vec A) (q : Candidate A) :
    (univ.filter fun i => H.short e h q i ≠ 0).card ≤ 2 := by
  cases q with
  | none =>
    have hsub : (univ.filter fun i => H.short e h none i ≠ 0) ⊆ {e} := by
      intro i hi
      by_contra ne
      simp only [mem_singleton] at ne
      simp [short,ne] at hi
    exact (card_le_card hsub).trans (by simp)
  | some p =>
    obtain ⟨c,x⟩ := p
    have hsub : (univ.filter fun i => H.short e h (some (c,x)) i ≠ 0) ⊆ {e,c} := by
      intro i hi
      by_contra ne
      simp only [mem_insert,mem_singleton,not_or] at ne
      simp [short,Pi.single_apply,ne.1,ne.2] at hi
    exact (card_le_card hsub).trans ((card_insert_le e {c}).trans (by simp))

theorem private_probe (a : Vec A) (extract : a ᵥ* H.rep = Pi.single H.terminal 1)
    (reader : H.Reader e) (hf : H.t < f) (low : H.day-f < H.t) (ok : H.Valid f v) :
    a ⬝ᵥ H.out v = (Pi.single e 1 : Vec A) ⬝ᵥ H.out v := by
  rw [single_dotProduct,one_mul, reader.get hf low ok,out,dotProduct_mulVec,extract,
    single_dotProduct,one_mul]

end GMP.Graphic.Shell
