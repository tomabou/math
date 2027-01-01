import FastLDMI.Blocking.Pipe.Scalar.LayerRun

/-!
# Reading the two packet streams without a parse tree

At a leaf the next lower reply supplies the outcome. On return from
a child the option tag decides whether to cut the search short. The
parser starts on the unconsumed suffixes. All transitions include the
published token and lower-reply charges.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Tokens
open Finset LDMI Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K}

local notation "Bk" => CacheBook I X K
local notation "Si" => Sides I
local notation "Fd" => ForkData I X K
local notation "Rp" => Reply I K
local notation "Pn" => Plan I K
local notation "Pk" => PacketLog I X K
local notation "St" => Stroke I X K
local notation "Pair" => Bk × Option Pn
local notation "Pick" => Bk × Rp
variable {st st₀ st₁ st₂ : List (Stroke I X K)} {out₀ out₁ out₂ : List (Reply I K)}
    {d : PathLog I X K} {f : FlatLog I X K} {g : DuelLog I X K}
    {ψ : I → I} {v : CacheBook I X K} {s : Sides I}

def ascent (w : Zone I X K) (i : I) (t : Result (Pair)) : Result (Pair) :=
  let v := pathRise w i t.value
  ⟨v.value,descendPath+t.cost+callWith 2+v.cost+produce 2⟩

def again (t : Result (Pair)) (v : Result Bk) (r : Result (Pair)) : Result (Pair) :=
  ⟨r.value,descendPath+t.cost+callWith 3+v.cost+callWith 2+r.cost+produce 2⟩

inductive Path (w : Zone I X K) : List St → List Rp → Bk → List St → List Rp →
    Result (Pair) → Prop
  | leaf {e r st rs b} :
      Path w (.descend e none::st) (r::rs) b st rs
        (let a := pathReply w b e r
         ⟨a.value,tokenRead 2+test1+callWith 2+a.cost+produce 2⟩)
  | cut {e i a st rs b s₁ r₁ t} :
      Path w st rs b s₁ r₁ t → t.value.2.isSome = true →
      Path w (.descend e (some (i,a))::st) rs b s₁ r₁ (ascent w i t)
  | resume {e i a st rs b s₁ r₁ t s₂ r₂ x} :
      Path w st rs b s₁ r₁ t → t.value.2.isSome = false →
      Path w s₁ r₁ (pathResume w t.value.1 a e).value s₂ r₂ x →
      Path w (.descend e (some (i,a))::st) rs b s₂ r₂ (again t (pathResume w t.value.1 a e) x)

theorem tag (w : Zone I X K) (d : PathLog I X K) (h : d.valid) (b : Bk) :
    (pathMachine w d b).value.2.isSome = d.won := by
  have t := congrArg (fun q => q.2.isSome) (pathMachine_value w d b)
  exact t.trans (PathLog.shape d h _ _)

theorem parse_path (w : Zone I X K) (b : Bk) (h : d.valid) (st : List St) (rs : List Rp) :
    Path w (d.strokes ++ st) (d.answers ++ rs) b st rs (pathMachine w d b) := by
  induction d generalizing b st rs with
  | leaf => exact .leaf
  | cut e i a d ih =>
    exact .cut (ih b h.1 st rs) ((tag w d h.1 b).trans h.2)
  | resume e i a d n ih jh =>
    simp only [PathLog.strokes,PathLog.answers,List.cons_append,List.append_assoc]
    exact .resume (ih b h.1 _ _) ((tag w d h.1 b).trans h.2.1) (jh _ h.2.2 st rs)

theorem Path.recover {p : Result (Pair)} (h : Path w st out₀ v st₁ out₁ p) :
    ∃ d : PathLog I X K, d.valid ∧ st = d.strokes ++ st₁ ∧ out₀ = d.answers ++ out₁ ∧
      p = pathMachine w d v := by
  induction h with
  | @leaf e r => exact ⟨.leaf e r,trivial,rfl,rfl,rfl⟩
  | @cut e i a st rs b s₁ r₁ t h j ih =>
    obtain ⟨d,u,rfl,rfl,rfl⟩ := ih
    exact ⟨.cut e i a d,⟨u,(tag w d u b).symm.trans j⟩,rfl,rfl,rfl⟩
  | @resume e i a st rs b s₁ r₁ t s₂ r₂ x h j g ih jh =>
    obtain ⟨d,u,rfl,rfl,rfl⟩ := ih
    obtain ⟨n,b₁,rfl,rfl,rfl⟩ := jh
    refine ⟨.resume e i a d n,⟨u,(tag w d u b).symm.trans j,b₁⟩,?_,?_,rfl⟩
    · simp only [PathLog.strokes,List.cons_append,List.append_assoc]
    simp only [PathLog.answers,List.append_assoc]

theorem Path.unique {p q : Result (Pair)} (h : Path w st out₀ v st₁ out₁ p)
    (e : Path w st out₀ v st₂ out₂ q) : st₁ = st₂ ∧ out₁ = out₂ ∧ p = q := by
  obtain ⟨d,u,r,j,rfl⟩ := h.recover
  obtain ⟨a,b,k,l,rfl⟩ := e.recover
  obtain ⟨rfl,rfl,rfl⟩ := PathLog.parse u b (r.symm.trans k) (j.symm.trans l)
  exact ⟨rfl,rfl,rfl⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Tokens
