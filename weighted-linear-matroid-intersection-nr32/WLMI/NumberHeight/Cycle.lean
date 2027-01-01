import WLMI.NumberHeight.Evaluation

/-! # Matching the bounded iteration to the countdown loop of the machine -/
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

theorem Executed.cycle {d : Step X Y} (L : Laws C)
    (hp : Executed C h ι z s b p) (hd : Executed C h ι z s b d) :
    Executed C h ι z s b (.loop p d) := by
  intro x hx
  rw [Inspect] at hx
  let A := encode C s z (X:=X) x
  let f := iterate (fun t y => d.eval h s (fun u => z (ι u)) (x,t,y))
    (p.eval h s (fun u => z (ι u)) x)
  let M := tree (cycleIn (K:=K) (A:=Hub K N k) (X:=X.val K N) (Y:=Y.val K N)
    (N:=N)).program
  change C.safe b (.fold N (code K h ι p) (.seq M (code K h ι d))) A
  apply L.fold (fun i y => y = output C Y N (f (N-i))) (hp x hx.1)
  · rw [evaluated,Nat.sub_self]
    rfl
  intro i hi y hy
  rw [hy]
  have e : C.out M (.prod A (.prod (.nat i) (output C Y N (f (N-(i+1)))))) =
      encode C s z (X:=X ⊗ₜ .nat ⊗ₜ Y) (x,N-1-i,f (N-(i+1))) :=
    cycle_input C s z X Y x ⟨i,hi⟩ _
  have eq : N-(i+1) = N-1-i := by omega
  constructor
  · apply C.seq (C.free rfl)
    rw [e,eq]
    exact hd _ (hx.2 _ (by omega : N-1-i < N))
  · rw [C.out_seq,e,eq,evaluated,show N-i = (N-1-i)+1 by omega]
    rfl

theorem Executed.table {d : Expr (X ⊗ₜ .nat) Y}
    (hd : Executed C h ι z s b d) : Executed C h ι z s b (.table d) := by
  intro x hx
  change C.safe b (.table N (.seq (tree (vectorIn (K:=K) (A:=Hub K N k)
    (X:=X.val K N) (N:=N)).program) (code K h ι d))) (encode C s z (X:=X) x)
  apply C.table
  intro t
  apply C.seq (C.free rfl)
  rw [vec_input]
  exact hd _ (hx t)

end WLMI.NumberHeight
