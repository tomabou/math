import FastLDMI.Global.Seek.Decide

/-! # A branch comparison through the previous catalog -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Seek
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}


def query (v : Axis V) (D : Finset V) (w : Book V K) (b : Entry V W K) (keep : Mask V) := do
  let z ← ref b.toNode
  let i ← ref z.hub
  let n ← ref b.n
  let y ← Slate.find w i n
  Pulse.cases y (fun _ => ref false) fun a => consult v D keep b a

theorem query_time (a : Form v γ d Q b) :
    (query v D w b keep).time ≤ 217+159*v.len+166*mass b := by
  simp only [query,bind_time,ref_time,ref_val,find_time,find_val,Pulse.cases]
  cases w b.hub b.n with
  | none => simp;omega
  | some o =>
    have := consult_time (D:=D) (keep:=keep) a o
    dsimp only;omega

theorem Form.size (a : Form v γ d Q b) : b.n = b.scope.card := by cases a <;> rfl

theorem query_val (a : Form v γ d Q b) (o : Forest P (inside E) T L)
    (x : Stores w E T) :
    (query v D w b keep).val ↔
      ∃ A, Member E T A ∧ Select D keep A b.toNode := by
  simp only [query,bind_val,ref_val,find_val,a.size,Pulse.cases]
  cases k : w b.hub b.scope.card with
  | none =>
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨A,t,y⟩
    have := (x _ _ A).mpr ⟨t,y.key⟩
    rw [k] at this; contradiction
  | some o₀ =>
    obtain ⟨m,t⟩ := (x _ _ _).mp k
    rw [consult_val a (m.live o) (congrArg Prod.fst t)]
    constructor
    · exact fun u => ⟨_,m,u⟩
    rintro ⟨A,y,u⟩
    exact (y.unique o m (u.key.trans t.symm)) ▸ u

end
end FastLDMI.Global.Seek
