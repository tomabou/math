import NR15.Tier.SyModeCost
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


abbrev Pay (F : Type) := Prep F × Mode F × ℕ
abbrev Weigh (F : Type) := Pay F × ℕ × ℕ

def weighed (s : Weigh F) :=
  let g := s.1.2.1
  let y := s.1.1.2
  min (if g.1 = 1 ∧ 0 < (coil y).1 then (coil y).1 else s.1.2.2)
    (min s.2.1 s.2.2)

include q₀ q₁

theorem pay_duration :
    Paid F (fun i => ((B i,x₀ i),y₀ i,cap i))
      (fun i => duration (B i) (x₀ i) (y₀ i) (cap i)) T := by
  have u : Fixed F (fun z : Pay F => (z.1.1,time z.1.2,left z.1.2,first z.2.1,z.2.2)) := by
    wireStep
  have v : Fixed F (fun z : Pay F => (z.1.1,time z.1.2,rolled z.1.2 z.2.1,last z.2.1,z.2.2)) := by
    wireStep
  let a := fun i => ((B i,x₀ i),y₀ i,cap i)
  have y := (u.paid a q₀).seq (pay_scan q₀ q₁ _ _ _ _)
  have z := (v.paid a q₀).seq (pay_scan q₀ q₁ _ _ _ _)
  exact (Paid.input.pair (y.pair z)).seq
    ((show Fixed F (weighed (F:=F)) by wireStep).paid _ q₀)

theorem pay_ticket :
    Paid F (fun i => ((B i,x₀ i),cap i)) (fun i => ticket (B i) (x₀ i) (cap i)) T := by
  let a := fun i => ((B i,x₀ i),cap i)
  have u := Paid.input (F:=F) (a:=a) (T:=T)
  have v := u.fst.seq (pay_mode q₀ q₁ x₀)
  have r := u.fst.pair (v.pair u.snd)
  exact u.fst.snd.pair (v.pair (r.seq (pay_duration q₀ q₁ _ _ _)))

theorem pay_feed (p : J → Ticket F) :
    Paid F (fun i => ((B i,p i),cap i))
      (fun i => feed (B i) (cap i) (p i)) T := by
  let a := fun i => ((B i,p i),cap i)
  have u := Paid.input (F:=F) (a:=a) (T:=T)
  have z := ((u.fst.fst.pair (u.fst.snd.seq (fixed_step.paid _ q₀))).pair u.snd).seq
    (pay_ticket q₀ q₁ _ _)
  have y : Fixed F (fun x : Ticket F × Ticket F =>
      if x.1.2.1.1 < 3 ∧ 0 < x.1.2.2 then x.2 else x.1) := by wireStep
  exact (u.fst.snd.pair z).seq (y.paid _ q₀)

theorem pay_route (j : ℕ) :
    Paid F (fun i => ((B i,x₀ i),cap i))
      (fun i => route (B i) (x₀ i) (cap i) j) T := by
  induction j with
  | zero => exact pay_ticket q₀ q₁ x₀ cap
  | succ j h =>
    have u := Paid.input (F:=F) (a:=fun i => ((B i,x₀ i),cap i)) (T:=T)
    exact ((u.fst.fst.pair h).pair u.snd).seq (pay_feed q₀ q₁ _ _)

end NR15.Solo
