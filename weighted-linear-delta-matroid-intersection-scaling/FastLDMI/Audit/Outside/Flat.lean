import FastLDMI.Audit.Outside.Path

/-! The flat token either links two names immediately or supplies the
new pivot and value handle. The latter branch consumes a path from the
same two source cursors. -/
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

def submit (w : Zone I X K) (a e : X) (p : Result (Pair)) : Result (Pair) :=
  let l := pathJoin w a e e p.value
  ⟨l.value,callWith 2+p.cost+callWith 4+l.cost+produce 2⟩

def relay (w : Zone I X K) (a b i j : X) (v : Result (Pair)) : Result (Pair) :=
  let p := submit w i j v
  let l := pathWrap w a p.value
  let r := pathWrap w b l.value
  ⟨r.value,callWith 4+p.cost+callWith 2+l.cost+callWith 2+r.cost+produce 2⟩

def lifted (w : Zone I X K) (a b e : X) (v : Result Bk) (p : Result (Pair)) :
    Result (Pair) :=
  let r := submit w a e p
  let u := pathJoin w a b e r.value
  ⟨u.value,tokenRead 3+readNode 3+callWith 5+v.cost+callWith 4+r.cost+
      callWith 4+u.cost+produce 2⟩

inductive Flat (w : Zone I X K) : List St → List Rp → Bk → List St → List Rp →
    Result (Pair) → Prop
  | stop {a b st rs v} :
      Flat w (.flat a b none::st) rs v st rs
        (let r := (linkCells w).run (v,a,b,∅)
         ⟨(r.value,none),tokenRead 3+test1+fetch1+callWith 4+r.cost+formNode 0+produce 2⟩)
  | lift {a b e x z st rs v s₁ r₁ p} :
      Path w st rs (loadFresh w v b e x z).value s₁ r₁ p →
      Flat w (.flat a b (some (e,x,z))::st) rs v s₁ r₁
        (lifted w a b e (loadFresh w v b e x z) p)

theorem parse_flat (w : Zone I X K) (v : Bk) (a : f.valid) (st : List St) (rs : List Rp) :
    Flat w (f.strokes ++ st) (f.answers ++ rs) v st rs (flatMachine w f v) := by
  cases f with
  | stop => exact .stop
  | lift b c e x z d => exact .lift (parse_path w _ (d:=d) a st rs)

theorem Flat.recover {p : Result (Pair)} (h : Flat w st out₀ v st₁ out₁ p) :
    ∃ f : FlatLog I X K, f.valid ∧ st = f.strokes ++ st₁ ∧ out₀ = f.answers ++ out₁ ∧
      p = flatMachine w f v := by
  induction h with
  | @stop a b => exact ⟨.stop a b,trivial,rfl,rfl,rfl⟩
  | @lift a b e x j _ _ _ _ _ _ q =>
    obtain ⟨d,u,rfl,rfl,rfl⟩ := q.recover
    exact ⟨.lift a b e x j d,u,rfl,rfl,rfl⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Tokens
