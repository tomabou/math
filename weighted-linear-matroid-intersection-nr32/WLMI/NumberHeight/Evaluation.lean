import WLMI.NumberHeight.Op

/-! # Representing an expression environment, its input and its result -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace WLMI.NumberHeight
open Height PivotBits Design WeightBits
open ThreadBits (Poly)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N a b i j k m : ℕ}
  {X Y Z : Ty} {s : Fin N → K} {w : Design.Name → ℕ} {h : 0 < N}
  {p : Expr X Y} {q : Expr Y Z}
open History
open Twin (tree instruction)
open ThreadBits (Machine Laws)
variable {C : Machine K} {o : Op X Y} {ι : Design.Name → Fin k} {z : Fin k → ℕ}
set_option linter.unusedSectionVars false

def encode (C : Machine K) (s : Fin N → K) (z : Fin k → ℕ) (x : X.val K N) : V :=
  (Twin.pair (hub C.link N k) (X.rel C.link N)).repr ((z,s),x)

def output (C : Machine K) (Y : Ty) (N : ℕ) (y : Y.val K N) : V :=
  (Y.rel C.link N).repr y

def code (K : Type) [Field K] [DecidableEq K] (h : 0 < N) (ι : Design.Name → Fin k)
    (p : Expr X Y) : Twin.Tree := tree (p.impl (K:=K) h ι).program

theorem evaluated (C : Machine K) (h : 0 < N) (ι : Design.Name → Fin k)
    (s : Fin N → K) (z : Fin k → ℕ) (x : X.val K N) (p : Expr X Y) :
    C.out (code K h ι p) (encode C s z (X:=X) x) =
      output C Y N (p.eval h s (fun a => z (ι a)) x) :=
  C.repr (p:=p.impl h ι) (Expr.paired h ι C.link p) ((z,s),x)

theorem vec_input (C : Machine K) (s : Fin N → K) (z : Fin k → ℕ)
    (X : Ty) (x : X.val K N) (t : Fin N) :
    C.out (tree (vectorIn (K:=K) (A:=Hub K N k) (X:=X.val K N) (N:=N)).program)
      (.prod (encode C s z (X:=X) x) (.nat t.val)) =
      encode C s z (X:=X ⊗ₜ .nat) (x,t.val) :=
  C.repr (p:=vectorIn) (Twin.Proofs.WLMI.Design.vectorIn C.link (hub C.link N k)
    (X.rel C.link N)) (((z,s),x),t)

theorem cycle_input (C : Machine K) (s : Fin N → K) (z : Fin k → ℕ)
    (X Y : Ty) (x : X.val K N) (t : Fin N) (y : Y.val K N) :
    C.out (tree (cycleIn (K:=K) (A:=Hub K N k) (X:=X.val K N) (Y:=Y.val K N) (N:=N)).program)
      (.prod (encode C s z (X:=X) x) (.prod (.nat t.val) (output C Y N y))) =
      encode C s z (X:=X ⊗ₜ .nat ⊗ₜ Y) (x,N-1-t.val,y) :=
  C.repr (p:=cycleIn) (Twin.Proofs.WLMI.Design.cycleIn C.link (hub C.link N k)
    (X.rel C.link N) (Y.rel C.link N)) (((z,s),x),t,y)

def Executed (C : Machine K) (h : 0 < N) (ι : Design.Name → Fin k)
    (z : Fin k → ℕ) (s : Fin N → K) (b : ℕ) (p : Expr X Y) : Prop :=
  ∀ x : X.val K N, Inspect C.g h s (fun a => z (ι a)) b p x →
    C.safe b (code K h ι p) (encode (X:=X) C s z x)

end WLMI.NumberHeight
