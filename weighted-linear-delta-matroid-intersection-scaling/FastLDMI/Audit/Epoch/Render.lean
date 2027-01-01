import FastLDMI.Audit.Epoch.Tile

/-! The stage interpreter evaluates array reads against the installed
table, and its diagonal sweeps against explicit factors. It uses the
measured primitive code for all other operations. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

open MM (Result)
variable {r : LocalData I K} {M : I → I → K} {f : P → Q}

def Aligned (w : Zone I X K) (M : I → I → K) := ∀ i ∈ w.stock, M i = w.matrix i

def access (M : I → I → K) {P Q : Type} {n : ℕ} {f : P → Q} (op : View w n f) (x : P) : Q :=
  match op with
  | .gated => restricted w.stock M x
  | _ => f x

omit [DecidableEq K] [Fintype I] [Fintype X] in
theorem access_eq (h : Aligned w M) (op : View w n f) (x : P) :
    access M op x = f x := by
  cases op <;> try rfl
  change restricted w.stock M x = restricted w.stock w.matrix x
  unfold restricted
  split
  next hx => exact h x hx
  rfl

def render (r : LocalData I K) (M : I → I → K) {P Q : Type} {n : ℕ}
    {f : P → Q} (c : Program w n f) (x : P) : Result Q :=
  match c with
  | .micro q _ => invoke q x
  | .access (n:=j) q => ⟨access M q x,j⟩
  | .make (n:=j) _ => ⟨f x,j⟩
  | .expose q => ⟨f x,q.time x⟩
  | .diagonal => tile r w.dia w.H x
  | .closure =>
      let v := collect K w.plan.row w.T x.1 x.2
      ⟨v.value,3+v.cost⟩
  | .pair a b =>
      let u := render r M a x
      let v := render r M b x
      ⟨(u.value,v.value),u.cost+v.cost+2⟩
  | .seq a b =>
      let u := render r M a x
      let v := render r M b u.value
      ⟨v.value,u.cost+v.cost+1⟩
  | .bind a b =>
      let u := render r M a x
      let v := render r M b (x,u.value)
      ⟨v.value,u.cost+v.cost+3⟩
  | .branch a b c =>
      let u := render r M a x
      let v := if u.value then render r M b x else render r M c x
      ⟨v.value,u.cost+1+v.cost⟩
  | .opt a b c =>
      let u := render r M a x
      let v := match u.value with
        | none => render r M b x
        | some y => render r M c (x,y)
      ⟨v.value,u.cost+3+v.cost⟩
  | .cases a b c =>
      let u := render r M a x
      let v := Sum.elim (fun y => render r M b (x,y)) (fun y => render r M c (x,y)) u.value
      ⟨v.value,u.cost+3+v.cost⟩
  | .cap a _ => render r M a x

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
