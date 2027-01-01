import WLMI.Generator.Linear.StageSchema

/-! # Generation of a fixed bilinear search expression at variable capacity -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open Design

theorem scalarStep (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)] (N : C → ℕ) {X Y : Ty}
    (a : Op X Y) : Emits C (fun i => Tree.atom
      (Twin.instruction (a.scalar (K:=K i) (N:=N i)))) := by
  apply (Emits.leaf (Twin.instruction (a.scalar (K:=ℚ) (N:=0)))).change
  intro i; cases a <;> rfl

theorem Proofs.WLMI.Design.Expr.impl (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (N : C → ℕ) (static_k : ℕ) (static_X static_Y : Ty)
    (h : ∀ i, 0 < N i) (static_ι : Design.Name → Fin static_k)
    (static_e : Design.Expr static_X static_Y) (gen_3 : Ix C N) :
    Emits C (fun i => tree (static_e.impl (K:=K i) (h i) static_ι).program) := by
  induction static_e with
  | atom a => exact Emits.seq (Emits.leaf .snd) (scalarStep C K N a)
  | @localGate X d b p =>
    refine Emits.seq (Proofs.WLMI.Design.headIn C K kf kd N (fun _ => d) (fun _ => static_k)
      (fun i => X.val (K i) (N i)) h gen_3 (Ix.const d))
      (q:=fun i => tree (p.impl (Twin.world (K i))).program) ?_
    exact (Emits.fixed (tree (p.impl (Twin.world ℚ)).program)).change fun i =>
      (p.twins (Twin.world ℚ) (Twin.world (K i)) (Twin.base fun _ _ => True)).same
  | slot a => exact Emits.seq (Emits.pair (Emits.seq (Emits.leaf .fst) (Emits.leaf .fst))
      (Emits.index (Ix.const static_k) (Ix.const (static_ι a).val))) (Emits.read (Ix.const static_k))
  | size => exact Emits.seq (Emits.seq (Emits.leaf .fst) (Emits.leaf .snd)) (Emits.len gen_3)
  | alphabet => exact Emits.seq (Emits.leaf .fst) (Emits.leaf .snd)
  | seq _ _ ip iq => exact Emits.seq (Emits.pair (Emits.leaf .fst) ip) iq
  | pair _ _ ip iq => exact Emits.pair ip iq
  | ite _ _ _ ic ip iq => exact Emits.branch ic ip iq
  | read _ _ ip ii =>
    exact Emits.seq (Emits.pair ip
      (Emits.seq ii (Proofs.WLMI.Design.addrCode C K kf kd N h gen_3))) (Emits.read gen_3)
  | @table X Y p ip =>
    exact Proofs.WLMI.Design.vector C K kf kd N (fun i => p.time (N i))
      (fun i => Hub (K i) (N i) static_k) (fun i => X.val (K i) (N i)) (fun i => Y.val (K i) (N i))
      _ (fun i => p.impl (h i) static_ι) gen_3 ip
  | @loop X Y p q ip iq =>
    exact Proofs.WLMI.Design.cycle C K kf kd N (fun i => p.time (N i)) (fun i => q.time (N i))
      (fun i => Hub (K i) (N i) static_k) (fun i => X.val (K i) (N i)) (fun i => Y.val (K i) (N i))
      _ _ (fun i => p.impl (h i) static_ι) (fun i => q.impl (h i) static_ι) gen_3 ip iq

end WLMI.Setup
