import NR15.Root.HtChain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Guard
open NR15.Control
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {S X Y Z : Type}
  {g h i j m n k d : ℕ} {μ δ σ : ℝ}
variable {t : Stage F} {s s' : S} {p : I → S} {u : I → Stage F}

namespace System
open NR15.Control.Machine (Loc Arg increment fixed_adapt)
variable (a : System F S X) {x : Loc F S}


theorem idle (t : Stage F) (s : S) (n : ℕ) :
    a.schedule.reach (t,s,0) n = (t,s,0) ∧ a.schedule.charge (t,s,0) n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Loop.charge_next,Loop.reach_next,ih.1,ih.2,Nat.cast_add_one]
    exact ⟨rfl,rfl⟩

theorem finish {n g : ℕ} (v : a.allowed t s g) (p : 0 < g) (q : g ≤ t.rows) (b : t.rows < g+n) :
    ∃ y l ds c, a.Chain t s g y l ds c ∧
      a.schedule.reach (t,s,g) n = (t,y,0) ∧
      a.schedule.charge (t,s,g) n ≤ c + n := by
  induction n generalizing g s with
  | zero => omega
  | succ n ih =>
    rw [Loop.after,Loop.charge_after]
    have eq : a.schedule.next (t,s,g) =
        (t,(a.ask t s g).2,increment t.rows g (a.ask t s g).1) := by
      change a.advance _ = _
      simp only [advance,ite_eq_right p.ne']
    have c₀ : a.schedule.fee (t,s,g) = a.bill t s g := by
      change a.expense _ = _
      simp only [expense,ite_eq_right p.ne']
    rw [eq,c₀,increment]
    split
    · next z =>
        obtain ⟨h₀,h₁⟩ := a.idle t (a.ask t s g).2 n
        refine ⟨_,_,_,_,.last v p q z,h₀,?_⟩
        rw [h₁];gcongr;omega
    next z =>
      obtain ⟨u,b,_,f⟩ := a.move t s g v.1 (v.2.room p q) p q
      have d := f.bounded
      obtain ⟨y,l,ds,c,w,e,h⟩ :=
        ih ⟨u,by rw [b];exact v.2.next p⟩ (by omega : 0 < 2*g) (by omega) (by omega)
      refine ⟨_,_,_,_,.more v p q (by omega) (by omega) w,e,?_⟩
      rw [Nat.cast_add_one];linarith only [h]


end System
end Guard
end NR15.Root.High
