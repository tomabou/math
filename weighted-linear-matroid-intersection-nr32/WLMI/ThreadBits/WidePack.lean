import WLMI.ThreadBits.WideSetup
import WLMI.ThreadBits.Types

noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.Twin WLMI.History WLMI.Model WLMI.PivotBits.TraceCheck
variable {K : Type} [Field K] [DecidableEq K]
variable {X Y : Type} {r n : ℕ}
theorem cast_program {f g : X → Y} {a : ℕ} (h : Build K f a = Build K g a)
    (p : Build K g a) (he : f = g) :
    tree (h.mpr p).program = tree p.program := by
  subst f
  rfl

theorem change_plain : plain (tree (Build.changeCell (K:=K) (X:=X) (n:=n)).program) = true := by
  unfold Build.changeCell Build.limit Build.table
  simp only [tree,plain]
  rw [cast_program]
  · rfl
  · funext x
    simp only [Function.update_apply]

theorem rep_plain {f : X → Fin n → Y} {i : X → Fin n} {g : X → Y} {a b c}
    (p : Build K f a) (u : Build K i b) (q : Build K g c)
    (hp : plain (tree p.program) = true) (hu : plain (tree u.program) = true)
    (hq : plain (tree q.program) = true) :
    plain (tree (Build.replace p u q).program) = true := by
  change (plain (tree p.program) && (plain (tree u.program) && plain (tree q.program)) &&
    plain (tree (Build.changeCell (K:=K) (X:=Y) (n:=n)).program)) = true
  rw [hp,hu,hq,change_plain]
  rfl

theorem alt {a b c} (ha : plain a = true) (hb : plain b = true) (hc : plain c = true) :
    plain (.branch a b c) = true := by
  rw [plain,ha,hb,hc]; rfl

theorem loop {a b} (ha : plain a = true) (hb : plain b = true) :
    plain (.fold n a b) = true := by
  rw [plain,ha,hb]; rfl

theorem slots {m : ℕ} (i : Fin n) :
    plain (tree (Normalize.packCode (K:=K) (r:=r) (m:=m) i).program) = true := by
  apply cat
  · apply loop
    · rfl
    · apply alt
      · rfl
      · apply choose
        · rfl
        · rfl
        · apply fork
          · rfl
          · apply rep_plain <;> rfl
      · rfl
  · rfl
end WLMI.ThreadBits.Wide
end
