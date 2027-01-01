import WLMI.Delay.Rapid

/-! # The blocking half of the pass, with its random tape restricted to the columns -/
noncomputable section
namespace WLMI.Rapid
open Function Layer LV Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {w p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {R : Finset (Fin n)}
variable (J : Kit K r n N h k l) {z : Desk K r n}
  {b₀ b₁ : ℕ} (H : Fast.TreeCost K (Fin r) r b₀ b₁)

theorem Kit.len (J : Kit K r n N h k l) : n ≤ N := (Nat.le_add_right n r).trans J.size
theorem Kit.pos (J : Kit K r n N h k l) : 0 < N :=
  (J.trees.pos.trans_le J.trees.size).trans_le J.len

def branchIn (z : Input K r n N l) : Sparse.InitIn K r n l :=
  ((z.2.2,dualR z.1.1 z.2.2,slice J.len z.1.2),z.2.1)

def branchFee (n l : ℕ) := 80+n*40+l*(10+n*40)

def branchCode : Build K (branchIn J) (branchFee n l) := by
  apply Build.limit
  · exact pair (pair (atom .snd).proj₂ (pair
      ((pair (atom .fst).proj₁ (atom .snd).proj₂).seq compCode)
      ((atom .fst).proj₂.seq (sliceCode J.len J.pos)))) (atom .snd).proj₁
  · unfold branchFee; omega

def closeCode (M : MM.Shapes) : Cmd K (Input K r n N l) (Desk K r n) :=
  .pair (.seq (branchCode J).program (Sparse.phase J.trees (top r n) M))
    (.seq (.atom .snd) (.atom .snd))

def closeFee (n r h l : ℕ) := branchFee n l+Sparse.phaseFee h l n r+5

theorem close_ok (M : MM.Shapes) (hz : Sparse.Honest z.1.1)
    (hs : Start D F z.2 (dualR w z.2) (top r n) z.1.frame) :
    ∃ v : Desk K r n, Sparse.Honest v.1.1 ∧ closePhase w z.cfg = v.cfg ∧
    Likely (fun b : Bits N l =>
      let out := (closeCode J M).run ((w,b),z)
      out.1 = v ∧ out.2 + Sparse.reserve M h l v.1.1 ≤ closeFee n r h l+
        count (top r n) z.2 (dualR w z.2) z.1.frame*Sparse.moveRate M h l n r+
          Sparse.reserve M h l z.1.1) (Sparse.badCount r n) := by
  obtain ⟨v,hv,he,hh⟩ := Sparse.phase_ok J.trees M hz hs
  refine ⟨(v,z.2),hv,?_,?_⟩
  · exact Prod.ext he rfl
  apply (hh.slice J.len).map
  rintro b ⟨hu,ht⟩
  obtain ⟨ha,hb⟩ := (branchCode J).spec ((w,b),z)
  simp only [closeCode,Cmd.run,Atom.ticks,ha,branchIn,addCost,hu]
  exact ⟨trivial,by unfold closeFee; omega⟩

end WLMI.Rapid
