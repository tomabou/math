import FastLDMI.Execution.Subcall.Growth

/-! # Equivalence with the installed margin calculation -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 230000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Pages
open Margin
variable (w : Pages A B C) (R D : ℕ)

theorem boot_ok (a : A × ℕ) (v : B) (p c : ℕ) :
    w.tasks.start (a.1,(first a.2).out) (v,p) c ↔
      (w.boot a).val = (v,p) ∧ (w.boot a).time = c := by
  rw [boot,width_value];rfl

theorem exact_run : Exact (Margin.prepare w.tasks R D) (w.run R D) := by
  intro a x t
  constructor
  · rintro ⟨v,p,c,k,g,h,rfl⟩
    obtain ⟨u,rfl⟩ := (w.boot_ok a v p c).mp g
    obtain ⟨l,d,rfl⟩ := replay h
    refine ⟨_,⟨l,?_,rfl⟩,?_⟩
    · rw [u,width_value]
      exact d
    · rw [append,open_ticks]
  · rintro ⟨tape,⟨l,d,b⟩,e⟩
    rw [width_value] at d
    let v := (w.boot a).val
    refine ⟨v.1,v.2,(w.boot a).time,elapsed l,?_,d.original,?_⟩
    · apply (w.boot_ok a v.1 v.2 _).mpr
      exact ⟨rfl,rfl⟩
    · rw [e,b,append,open_ticks]

open Tier.Panel Tier.Tail
variable [DecidableEq T] [DecidableEq I] [Field K] [DecidableEq K]

def fixed (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ) :
    Pages (Memory T I K) (Progress T I K) (Memory T I K) :=
  ⟨startAt cfg α,stepAt cfg α,finishAt cfg π α⟩

theorem prepare_exact (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ) :
    Exact (Tier.Tail.prepare cfg π α R D) ((fixed cfg π α).run R D) :=
  exact_run (fixed cfg π α) R D

end Pages

end
end FastLDMI.Subcalls
