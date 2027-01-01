import FastLDMI.PressAudit.Supply
import FastLDMI.PressAudit.Circuit
import FastLDMI.Falcon.Main

/-! The machine returned by Falcon.solve has the concrete access program. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Arms Global Global.Finder Crag
set_option maxHeartbeats 45000
variable [Field K] [DecidableEq V] [DecidableEq K]

/-- A concrete stored circuit suffices for every choice of input reader.
The workspace dimension is local to this machine. -/
inductive Installed (m : Heavy.Machine V K) : Prop where
  | intro {H : Type} [DecidableEq H] (c : Program V H K) (h : Operates c m)

section
variable [DecidableEq H]
variable (w : Axis V) (d : Axis H) (k p : V) (S : Slots V) (f : V → K) (h : V)
    (q : V → ℤ) (a : ℤ) (C : Context V H K) (T : Folio V H K)
    (unpack : Finset H → Pulse (Finset V))

theorem finished (A R : List V) (z : Available T) :
    Installed (Falcon.finish w d k p S f h q a C T unpack A R).val := by
  obtain ⟨plan,e⟩ := z
  let r := (Pulse.tab d fun _ => Pulse.ref (0:K)).val
  let c : Program V H K := ⟨C.embed,plan,k::A,r,k,p,f,A⟩
  refine Installed.intro c ?_
  intro u x b
  simp only [Falcon.finish,Pulse.bind_val,Pulse.ref_val,Pulse.cons]
  exact evaluate_ok C e (k::A) r k p f A b

theorem produced (z : Available T) :
    Installed (Falcon.produce w d k p S f h q a C T unpack).val := by
  simp only [Falcon.produce,Pulse.bind_val]
  exact finished w d k p S f h q a C T unpack _ _ z

end

variable [Fintype V]

theorem entered {l : List V} (w : Axis V) (d : Axis (Crane.V l)) (k p : V)
    (S : Slots V) (f : V → K) (h : V) (q : V → ℤ) (a : ℤ) (n : ℕ)
    (z : Heron.Setup V (Crane.V l) K) :
    Installed (Falcon.enter w d k p S f h q a n z).val := by
  simp only [Falcon.enter,Pulse.bind_val,Pulse.ref_val]
  exact produced w d k p S f h q a z.C _ (Heron.extract w S l)
    (supplied w d z.C z.normal z.pair (.inl h) z.side n)

theorem run (n : ℕ) (w : Axis V) (k p : V) (S : Slots V) (B : Matrix V V K)
    (f : V → K) (h : V) (q : V → ℤ) (a : ℤ) (l : List V) :
    Installed (Falcon.run n w k p S B f h q a l).val := by
  rw [Falcon.run,Pulse.bind_val,Pulse.bind_val]
  exact entered (l := l) w _ k p S f h q a n _

/-- No promise on the result of a branch, pivot or local test. -/
theorem installed (n : ℕ) (w : Axis V) (k : V) (S : Slots V) (B : Matrix V V K)
    (f : V → K) (h : V) (q : V → ℤ) (a : ℤ) :
    Installed (Falcon.solve n w k S B f h q a).val := by
  rw [Falcon.solve,Pulse.bind_val,Pulse.bind_val]
  exact run n w k _ S B f h q a _

end
end FastLDMI.PressAudit
