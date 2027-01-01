import FastLDMI.Audit.Sites.Start
import FastLDMI.Audit.Flash

/-!
The source queue uses both the charged constructor and the complete
activity scan. Each table field below is a direct view of the new
store. In particular the selected physical mask is formed during the
initial pass and passed unchanged to `Post`.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Lane
variable [Fintype V] [DecidableEq K]

inductive Warm (l : List V) (n : ℕ) (π : TJ.Queue.Start l → V)
    (J : V → Board (Fin n) K) (H : Fin n → Fin n → K)
    (p : TJ.Queue.Start l) (T : List (Fin n × Fin n)) (a : Finset (Fin n))
    (old : Addr l n → Stamp (TJ.Queue.Start l) (Fin n) K) :
    List (Dag.Label (Addr l n) K) → (ℕ → Bool) → ℕ → Prop
  | run {o C r b U φ F W u x y} :
      o = BuildMany.order l n →
      C = TJ.Queue.feed π J H →
      r = launch l n C p a T old →
      b = Audit.Flash.fill C o.axis.indices o.axis.indices →
      ExecSeries o r.result.names b.result r.result.initial r.result.classes
        r.result.pairs U φ F x →
      Shield.Post o C b.result r.result.classes r.result.active r.result.pairs F W u y →
      Warm l n π J H p T a old W u (r.time+b.time+x+y)

theorem warm_iff {l : List V} {π : TJ.Queue.Start l → V}
    {J : V → Board (Fin n) K} {H : Fin n → Fin n → K}
    {p : TJ.Queue.Start l} {T : List (Fin n × Fin n)} {a : Finset (Fin n)}
    {W : List (Dag.Label (Addr l n) K)} {u : ℕ → Bool}
    (old : Addr l n → Stamp (TJ.Queue.Start l) (Fin n) K) :
    Warm l n π J H p T a old W u m ↔
      TJ.Queue.Generate (BuildMany.order l n) π J H p T a W u m := by
  obtain ⟨_,e,g,t,h,y,q⟩ := launch_exact l n (TJ.Queue.feed π J H) p a T old
  have v := Audit.Flash.flash_exact (BuildMany.order l n) π J H
  constructor
  · intro x
    cases x with
    | run _ _ _ _ f z =>
      subst_vars
      rw [g,v,t,e,y] at f
      rw [v,e,h,y] at z
      rw [q,v]
      exact .run f z
  intro x
  cases x with
  | run f z =>
    rw [← g,← v,← t,← e,← y] at f
    rw [← v,← e,← h,← y] at z
    rw [← q,← v]
    exact .run rfl rfl rfl rfl f z

end FastLDMI.Audit.Sites
