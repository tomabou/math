import Rank2.Weight

/-! Evaluation of a fixed grid point and a tournament of scores. -/
set_option autoImplicit false
noncomputable section
namespace Rank2

theorem height_add {K : Type} [Field K] {g : Gauge K} {x y : K} {b c : ℕ}
    (hx : height g x ≤ b) (hy : height g y ≤ c) : height g (x+y) ≤ b+c+3 := by
  obtain ⟨d,hd⟩ := Fits.of_height hx
  obtain ⟨e,he⟩ := Fits.of_height hy
  have he' := he.scale hd.1 hd.2.1
  rw [mul_comm, Nat.add_comm] at he'
  exact ((hd.scale he.1 he.2.1).add he').height_le

theorem height_zero {K : Type} [Field K] (g : Gauge K) : height g 0 ≤ 2 :=
  (Fits.zero g (b := 0) (d := 1) one_ne_zero (ValidScale.one _)).height_le

theorem height_one {K : Type} [Field K] (g : Gauge K) : height g 1 ≤ 2 :=
  (Fits.one g (b := 0) (d := 1) one_ne_zero (ValidScale.one _)).height_le

namespace Grid
open Code Run Elim
variable {K : Type} [Field K] [DecidableEq K] {m b n w H : ℕ}
    {B : Basic m K} {g : Gauge K}

def element (c : Word m) : Box m → Box m → Code (Buf m) Scalar
  | .inl _, .inl _ => .lit false
  | .inr i, .inl j => .sub (.lit false) (get (.seq .snd .fst) i j)
  | .inl i, .inr j =>
    if c j.1 = 0 then .lit false else get .fst i j
  | .inr i, .inr j =>
    .add (.lit (decide (i = j ∧ c j.1 ≠ 2)))
      (if c j.1 = 0 then .lit false else get (.seq .snd .snd) i j)

theorem element_ok (c : Word m) (hB : B.Small g b) (u v : Box m) :
    Meets ((element c u v).run (height g) B.buf) (point B c u v) 9 (b+7) ∧
    height g (point B c u v) ≤ b+7 := by
  have hz := height_zero g
  have ho := height_one g
  rcases u with u | u <;> rcases v with v | v
  · exact ⟨⟨rfl,(by decide : 1 ≤ 9), hz.trans (by omega)⟩, hz.trans (by omega)⟩
  · have hd := hB.1 u v
    by_cases he : c v.1 = 0
    · simp [element,point,hom,second,he,run,Meets,Run.step]
      omega
    · simp [element,point,hom,second,he,Code.get,atIdx,run,Meets,Run.step,Run.bind,Run.pure,
        Compress.Core.buf]
      omega
  · have h := height_sub hz (hB.2.1 u v)
    rw [zero_sub] at h
    simp [element,point,hom,Code.sub,Code.get,atIdx,run,Meets,Run.step,Run.bind,Run.pure,
      Compress.Core.buf,Arith.eval,Arith.cost]
    omega
  · let d : K := if u = v ∧ c v.1 ≠ 2 then 1 else 0
    let z : K := if c v.1 = 0 then 0 else B.Z u v
    have hd : height g d ≤ 2 := by unfold d; split <;> assumption
    have he : height g z ≤ b+2 := by
      unfold z
      split
      · omega
      · exact (hB.2.2 u v).trans (by omega)
    have ht := height_add hd he
    have eq : point B c (.inr u) (.inr v) = d+z := by
      by_cases h : c v.1 = 0 <;> by_cases hj : c v.1 = 2 <;> by_cases hu : u = v <;>
        simp [point,hom,d,z,first,second,h,hj,hu] at *
    rw [eq]
    have hh : height g (d+z) ≤ b+7 := by omega
    refine ⟨?_,hh⟩
    have hl : Meets ((Code.lit (decide (u = v ∧ c v.1 ≠ 2)) : Code (Buf m) Scalar).run
        (height g) B.buf) d 1 2 := by
      simp only [run,Run.step,Meets,decide_eq_true_eq]
      exact ⟨rfl,le_rfl,hd⟩
    have hr : Meets ((if c v.1 = 0 then Code.lit false else
        get (.seq .snd .snd) u v : Code (Buf m) Scalar).run (height g) B.buf) z 4 (b+2) := by
      unfold z
      split
      · exact ⟨rfl,(by decide : 1 ≤ 4),hz.trans (by omega)⟩
      · exact ⟨rfl,le_rfl,Nat.zero_le _⟩
    exact (op_meets .add hl hr (by omega) (by omega) hh).weaken (by decide) le_rfl

def materialize (c : Word m) : Code (Buf m) (Mat (Box m) (Box m)) := matrix (element c)

theorem materialize_meets (c : Word m) (hB : B.Small g b) (hn : 0 < n) (hm : m*4 ≤ n) :
    Expr g (materialize c) B.buf (point B c) (13*(n*n)) (b+7) := by
  have he := element_ok c hB
  have hc : Fintype.card (Box m) ≤ n := by simpa only [box_size] using hm
  exact ⟨(matrix_meets (M := point B c) (f := element c) (fun i j => (he i j).1)).weaken
    (area hn hc hc le_rfl) le_rfl, fun i j => (he i j).2⟩

def evaluate (p : Solve (Box m) (Box m)) (c : Word m) : Code (Buf m) (Scores m) :=
  .pair (((materialize c).seq p).seq .fst)
    (.pair (count (active c) Finset.univ.toList) (label (active c)))

def oneW (n m w : ℕ) := 13*(n*n) + w + 7*m + 1

theorem evaluate_meets {p : Solve (Box m) (Box m)} (hp : Gauss p w (4*n) H)
    (c : Word m) (hB : B.Small g b) (hn : 0 < n) (hm : m*4 ≤ n) :
    Meets ((evaluate p c).run (height g) B.buf) (score B c) (oneW n m w)
      (solveH n H (b+7)) := by
  obtain ⟨r,P,hr,hs,_⟩ := solve_expr (materialize_meets c hB hn hm) hp (by simpa only [box_size] using hm)
  have h := pair_meets hs (pair_meets (full_count (height g) B.buf (active c))
    (label_meets (height g) B.buf (active c)))
  rw [← hr.rank] at h
  exact h.weaken (by unfold oneW; omega) (by omega)

end Grid
end Rank2
