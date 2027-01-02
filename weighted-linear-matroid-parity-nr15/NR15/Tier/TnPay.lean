import NR15.Tier.TnGoal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Desk
open NR53 Front Classical NR15.Petal
variable {F : Type} [Field F] [DecidableEq F] {i j k n t m cap goal : ℕ}
  {z : Agenda F} {s : Series F} {cards : Fin n → Agenda F}
  {pairs : Fin n → Fin n × Fin n}
  {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 800000

theorem fixed_late :
    Fixed F (fun p : Agenda F × ℕ => latest p.1 p.2) := by
  unfold latest warn sound
  simp only [notices,Vault.scheduled_eq]
  wireStep

theorem fixed_limit :
    Fixed F (fun p : Agenda F × ℕ => deadline p.1 p.2) := by
  unfold deadline sound
  simp only [Vault.scheduled_eq]
  wireStep

theorem pay_goal (a : I → Series F × ℕ) (q : Budget T)
    (y : ∀ i, ((a i).1.1 : ℝ) ≤ T i) :
    Paid F a (fun i => goalAt (a i).1 (a i).2) T := by
  have u := Fixed.var (F:=F) (X:=(Series F × ℕ) × ℕ)
  have c := (u.fst.fst.snd.get u.snd).fst.pair u.fst.snd
  have b : Fixed F (fun x : Series F × ℕ => x.1.1) := by wireStep
  have e : Fixed F (fun p : (Series F × ℕ) × ℕ =>
      -(deadline (p.1.1.2 p.2).1 p.1.2 : ℤ)) :=
    Run.oppositeInt (Run.TierCompiler.integer (c.seq fixed_limit))
  have f : Fixed F (fun p : (Series F × ℕ) × ℕ =>
      (latest (p.1.1.2 p.2).1 p.1.2 : ℤ)) := Run.TierCompiler.integer (c.seq fixed_late)
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have l := (p.pair (b.argmax (.bit true) e a q y)).seq ((c.seq fixed_limit).paid _ q)
  have m := (p.pair (b.argmax (.bit true) f a q y)).seq ((c.seq fixed_late).paid _ q)
  have r : Fixed F (fun v : ℕ × ℕ × ℕ => if v.1 < v.2.1 then v.1 else v.2.2) := by wireStep
  exact (l.pair (p.snd.pair m)).seq (r.paid _ q)

end NR15.Chamber.Desk

