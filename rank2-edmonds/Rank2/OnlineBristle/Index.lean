import Rank2.OnlineBristle.Local
import Rank2.OnlineBristle.Budget
import Rank2.Forest.SlotPanel

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Elim Code Run Forest.Space Forest.Bristle OnlineThin Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Address I] [Field K] [DecidableEq K] {g : Gauge K} {x : A K}
    {h p G : ℕ} {D ε : ℝ} {P : ℕ[X]} {C : UniformMM.Config} {M : Matrix I (Line m) K}
    {y : Bank A I (Line m)}

open scoped Classical

noncomputable def choose (C : UniformMM.Config) (f : Support m) (e : I → Line m)
    (y : Bank A I (Line m)) (yes : Bool) : Select A (Thin.Choice (Line m)) :=
  if yes then localRows C (block f) e y else .label (blank _)

noncomputable def indexOn (C : UniformMM.Config) (Y : Memory m p) (e : I → Line m)
    (y : Bank A I (Line m)) (S : Finset Y.nodes) : Select A (Bristle.Index Y) :=
  Flow.collect fun i => choose C (Y.forest.set i) e y (decide (i ∈ S))

theorem index_ok [DecidableEq I] {Y : Memory m p} {e : I → Line m}
    (hd : 0 < D) (hε : 0 < ε) (hs : Ready C G D ε) (hp : Height G P)
    (hr : Reduced e M) (hy : Delivers g y x M 4 h) (hh : 2 ≤ h) :
    Selects g (indexOn C Y e y (Ballot.targets Y k)) x (Certified Y k e M)
      (2*m*Fintype.card I+Fintype.card I*capacity (D+80) ε m k) (P.eval (m+k+h)) := by
  let B := fun i : Y.nodes => block (Y.forest.set i)
  let T := fun i => InsideRows (B i) e
  let t := fun i => Fintype.card (T i)
  let q := fun i => choose C (Y.forest.set i) e y (decide (i ∈ Ballot.targets Y k))
  let Ok := fun i (v : Thin.Choice (Line m)) =>
    v.1 ≤ t i ∧ (i ∉ Ballot.targets Y k → v.1 = 0) ∧
      (i ∈ Ballot.targets Y k → Space.Hits (supplement (B i) e M) v.2)
  let cost := fun i => 3*Fintype.card I+(t i*capacity (D+80) ε m k-10*m*t i)
  have hu (i : Y.nodes) : Selects g (q i) x (Ok i) (cost i) (P.eval (m+k+h)) := by
    by_cases hi : i ∈ Ballot.targets Y k
    · simp only [q,choose,decide_eq_true hi,↓reduceIte]
      have ht := (block_bound hr (Y.forest.set i)).trans
        (Nat.mul_le_mul_left 2 (Ballot.target.mp hi).2)
      exact (local_ok hd hε hs hp ht hy hh).change fun _ hv =>
        ⟨hv.1,fun hn => (hn hi).elim,fun _ => hv.2⟩
    simp only [q,choose,decide_eq_false hi,Bool.false_eq_true,↓reduceIte]
    exact Selects.label ⟨Nat.zero_le _,fun _ => rfl,fun he => (hi he).elim⟩
  have ht := Selects.collect (F:=q) (U:=Ok) (v:=cost) hu
  have hn : Fintype.card Y.nodes ≤ m := Y.cover.bound.trans (Charge.count_le _)
  have hv := totalCost (k:=k) hd hε t (total_bound _ _ Y.cover.apart) hn
  exact (ht.weaken (hv.trans (Nat.le_add_left ..)) le_rfl).change
    fun _ hz => ⟨fun i => (hz i).1,fun i => (hz i).2.1,fun i => (hz i).2.2⟩

end Rank2.OnlineBristle

