import WLMI.ThreadBits.ReaderTop

/-! # Replay uses only persistent buffer operations and index operations -/
noncomputable section
namespace WLMI.ThreadBits.Readers
open WLMI.Model WLMI.Flow
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link Program pair vec stack opt same)
variable {K U V P X Y Z Q : Type} [Field K] [DecidableEq K] {C : Machine K}
    {ε ρ j n t u h b : ℕ}
    {I : Link U U} {D : U → Prop} {J : Link X X} {S : X → Prop}
    {H : Link Y Y} {A : Y → Prop} {W : Link Z Z} {B : Z → Prop}
    {G : Link V V} {E : Link Q Q} {F : Q → Prop} {T : Link P P} {R : P → Prop}

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open WLMI.Chase

variable {R₁ : Buffer.Store K ℕ n (100*(h+1)*n) (100*(h+1))}
    {R₂ : Buffer.Store K ℕ (n+n) (100*(h+1)*(n+n)) (100*(h+1))}

theorem top (ha : Buffers.Plain R₁) (hb : Buffers.Plain R₂) :
    plain (tree (Live.topCode R₁ R₂).program) :=
  Trees.plain_branch rfl rfl (fork (fork (cat rfl ha.change)
    (fork (cat rfl ha.change) (cat rfl hb.change))) rfl)

theorem unwind {a b c : Twin.Tree} (ha : plain a) (hb : plain b) (hc : plain c) :
    plain (.unwind a b c) := by rw [plain,ha,hb,hc]; rfl

theorem replay (ha : Buffers.Plain R₁) (hb : Buffers.Plain R₂) :
    plain (tree (Live.replayCode R₁ R₂).program) := by
  have hl : plain (tree (Live.lbCode R₁ R₂).program) :=
    Trees.plain_branch rfl (SparseChecks.plain_opt rfl rfl (top ha hb))
      (Trees.plain_branch rfl rfl (fork (fork rfl (fork rfl (cat rfl hb.change))) rfl))
  have hr : plain (tree (Live.rtCode R₁ R₂).program) :=
    Trees.plain_branch rfl rfl (fork (fork (cat rfl ha.change) rfl) rfl)
  have hu : plain (tree (Live.updateCode R₁ R₂).program) :=
    fork rfl (Trees.plain_sum rfl hr hl)
  have hf : plain (tree (Live.foldCode R₁ R₂).program) :=
    unwind rfl rfl (cat rfl hu)
  have he : plain (tree (Live.encodeCode R₁ R₂).program) :=
    fork (fork (cat rfl ha.make) (fork (cat rfl ha.make) (cat rfl hb.make))) rfl
  have hd : plain (tree (Live.decodeCode R₁ R₂).program) :=
    fork (fork (cat rfl ha.unload) (fork (cat rfl ha.unload) (cat rfl hb.unload))) rfl
  exact cat (cat (fork rfl (fork rfl (cat rfl he))) hf) (cat rfl hd)

theorem rows (hn : 0 < n) (v : ℕ) :
    plain (tree (Chase.rowsCode (K:=K) hn v).program) :=
  cat (fork rfl (cat rfl (Orders.sort rfl hn))) rfl

theorem toBoard (v : ℕ) (hn : 0 < n) (hh : n+n ≤ 2^h) :
    plain (tree (Chase.toBoardCode (K:=K) v hn hh).program) :=
  cat (fork rfl (fork rfl (cat rfl (Orders.scatter (Buffers.balanced _ _ _))))) rfl

end WLMI.ThreadBits.Readers
end
