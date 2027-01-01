import FastLDMI.Audit.Whole.Tape

/-! # Embedding the two actual Matoya code executions around a logged computation -/

namespace FastLDMI.Whole
open Scaling.DigitSteps
set_option maxHeartbeats 230000

variable {A B C D E X S : Type} {m : ℕ} {P : Scaling.Routines X S m}


variable {K W : Type} {o : LDMI.Ops K W} {f : A → E × B} {g : E × C → D}
  (p : LDMI.Code o f) (q : LDMI.Code o g)

/-- The inputs of the middle and final programs are taken from actual
returned data. Neither specification function occurs in the rule. -/
def splice (core : Route P B C) : Route P A D :=
  fun x y l => ∃ a z i b, p.Exec x a ∧ core a.value.2 z i ∧ q.Exec (a.value.1,z) b ∧
    y = b.value ∧ l = join a.trace i b.trace

theorem splice_single {core : Route P B C} (h : Single core) :
    Single (splice p q core) := by
  rintro x _ _ _ _ ⟨a,z,i,b,t,r,v,rfl,rfl⟩ ⟨a',z',i',b',t',r',v',rfl,rfl⟩
  have e : a = a' := ((p.exec_iff x a).mp t).trans ((p.exec_iff x a').mp t').symm
  subst a'
  obtain ⟨rfl,rfl⟩ := h r r'
  have j : b = b' := ((q.exec_iff _ b).mp v).trans ((q.exec_iff _ b').mp v').symm
  subst b'
  exact ⟨rfl,rfl⟩

theorem splice_iff (core : Route P B C) (x : A) (y : D) (t : ℕ) :
    Splice.exec p q (observe core) x y t ↔ observe (splice p q core) x y t := by
  unfold Splice.exec
  constructor
  · obtain ⟨a,ha,_⟩ := p.total x
    rw [LDMI.Code.run_eq ha]
    rintro ⟨z,s,⟨l,h,rfl⟩,k⟩
    obtain ⟨b,hb,_⟩ := q.total (a.value.1,z)
    simp only [LDMI.Execution.count,LDMI.Code.run_eq hb] at k
    exact ⟨_,⟨a,z,l,b,ha,h,hb,k.1,rfl⟩,(join_time _ _ _).trans k.2.symm⟩
  · rintro ⟨_,⟨a,z,l,b,ha,h,hb,rfl,rfl⟩,rfl⟩
    rw [LDMI.Code.run_eq ha]
    refine ⟨z,_,⟨l,h,rfl⟩,?_⟩
    simp only [LDMI.Execution.count,LDMI.Code.run_eq hb]
    exact ⟨trivial,join_time _ _ _⟩

end FastLDMI.Whole
