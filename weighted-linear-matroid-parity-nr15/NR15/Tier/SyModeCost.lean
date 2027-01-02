import NR15.Tier.SyNumbers
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}
variable [DecidableEq F] {f : Forecast F} {o w : State F}
variable {J : Type*} {T : J → ℝ}
  (q₀ : Budget T) {B : J → ArrayIn F} (q₁ : ∀ i, ((B i).1:ℝ) ≤ T i)
  (x₀ : J → State F) (y₀ : J → Mode F) (cap : J → ℕ)


abbrev Prep (F : Type) := ArrayIn F × State F
abbrev Offer (F : Type) := (Prep F × ℕ) × Bool × Bool

def judge (s : Offer F) : Mode F :=
  let z := s.1.1
  if s.1.2 < z.1.1 ∧ key z.1 z.2 s.1.2 ≠ 0 then
    if s.2.2 then (3,0) else (2,slope z.1 z.2 s.1.2)
  else if s.2.1 then (1,0) else (0,0)

include q₀ q₁

theorem pay_mode :
    Paid F (fun i => (B i,x₀ i)) (fun i => mode (B i) (x₀ i)) T := by
  let a := fun i => (B i,x₀ i)
  let m := fun i => best (B i).1 (key (B i) (x₀ i))
  let b := fun i => (a i,m i)
  have u : Paid F a b T := Paid.input.pair
    (pay_best q₀ a (f:=fun z => key z.1 z.2) Fixed.var.fst.fst (by wireStep) q₁)
  have y := pay_check q₀ b (f:=fun z => tailValue z.1.1 z.1.2)
    Fixed.var.fst.fst.fst (by wireStep) q₁
  have z := pay_check q₀ b (f:=fun z => remnant z.1.1 z.1.2 (slope z.1.1 z.1.2 z.2))
    Fixed.var.fst.fst.fst (by wireStep) q₁
  have v : Fixed F (judge (F:=F)) := by wireStep
  exact (u.pair (u.seq (y.pair z))).seq (v.paid _ q₀)

abbrev Probe (F : Type) := ArrayIn F × ℕ × Arc F × ℕ × ℕ

theorem pay_scan (r : J → Arc F) (t k n : J → ℕ) :
    Paid F (fun i => (B i,t i,r i,k i,n i)) (fun i => scanTo (B i) (t i) (r i) (k i) (n i)
      (B i).1) T := by
  have x := Fixed.var (F:=F) (X:=Probe F)
  have y : Fixed F (fun z : (Probe F × ℕ) × ℕ =>
      let a := z.1.1
      min z.2 (tick a.2.2.2.2 a.2.2.2.1 a.2.1 (a.1.2 z.1.2) a.2.2.1)) := by
    wireStep
  exact x.fst.fst.payScan x.snd.snd.snd.snd y _ q₀ q₁

end NR15.Solo
