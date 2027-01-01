import FastLDMI.Audit.Matoya.Aliases
import FastLDMI.Audit.Matoya.Cursor

/-!
# Reading the materialized slot

A mask view keeps exactly its backing block. A read consults one
position of the same block and has a one-step report identifying
that position. No condition is imposed on any out-of-range slot.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open FieldCheck.Address Report

variable [Field K] {o : Ops K ℚ} {z : K → Bool} {d : Axis I}
    {step : I → Report K A → Prop} {v : I → A} {m : Buffer A}
    {h : Report K Unit} {n : ℕ}

theorem access (z : K → Bool) (o : Ops K ℚ) (b : represents d v m) (i : I) :
    let r := single (K:=K) (v i) (.read (d.address i))
    fire z (Atom.read (o:=o) d) (v,i) r ∧ m (d.address i) = some r.value := ⟨rfl,b i⟩

theorem after_fill (z : K → Bool) (o : Ops K ℚ) (e : Materialized d step n v h)
    (stale : Buffer A) : ∃ dest, Fill d step n 0 stale dest h ∧ ∀ i : I,
      ∃ r : Report K A, fire z (Atom.read (o:=o) d) (v,i) r ∧
        dest (d.address i) = some r.value ∧ r.steps = [.read (d.address i)] := by
  obtain ⟨m,f,p⟩ := e stale
  exact ⟨m,f,fun i => ⟨_,(access z o p i).1,(access z o p i).2,rfl⟩⟩

theorem mask [DecidableEq I] {v : I → Bool} {m : Buffer Bool}
    {u : Report K (Finset I)} (b : represents d v m)
    (f : fire z (Atom.view (o:=o) d) v u) :
    u.steps = [.alias] ∧ ∀ i : I, ∃ r : Report K Bool,
      fire z (Atom.member (o:=o) d) (u.value,i) r ∧
        m (d.address i) = some r.value ∧ r.steps = [.read (d.address i)] := by
  change retype d.encode v u at f
  refine ⟨f.2.1,fun i =>
    ⟨single (d.encode u.value i) (.read (d.address i)),rfl,?_,rfl⟩⟩
  rw [f.1]
  exact b i

end FastLDMI.Audit.Matoya
