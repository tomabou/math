import NR15.Tier.ThinApply
/-! The two outer dimensions may be arbitrary. Only the number
of requested columns of the cell enters this bill. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Thin
open NR53 NR15.Tier.Stream NR15.Tier.Deal NR15.Tier.Trim
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R H D n : ℕ} {θ δ : ℝ}


def charge (a : Apply F) (θ δ : ℝ) :=
  fee (scale a) (rack (hand a)) (count a) (indices a).1 θ δ

variable (x : I → Apply F) {t : I → ℝ} (p : 0 < δ)
  (v : ∀ i, Fits (scale (x i)) (rack (hand (x i))) (t i))
  (b : ∀ i, middle (x i) ≤ rack (hand (x i)))

include p v b

theorem pay :
    Paid F x (fun i => run (x i)) (fun i => charge (x i) (t i) δ) := by
  let T := fun i => charge (x i) (t i) δ
  have g := tiles p v b (fun i => count (x i)) (fun i => (indices (x i)).1)
  have z := g.budget
  have a := Paid.input (F:=F) (a:=x) (T:=T)
  have e : Area (fun i => count (x i)) (fun i => plan (x i)) T := by
    obtain ⟨s,c,m⟩ := g.areas
    exact ⟨fun i => (s i).1,fun i => (m i).1,fun i => (s i).2.1,
      fun i => (c i).2.2,fun i => (m i).2.2,fun i => (s i).2.2⟩
  have y := g.multiply a.fst.fst a.fst.snd a.fst.fst
    (a.snd.fst.fst.thenFixed fixed_rack z)
    a.snd.fst.snd.snd.snd.fst.fst a.snd.snd.fst.fst
    (left x z e) (right x z e)
  exact (a.pair y).seq (assemble x z e _)

end NR15.Tier.Thin

