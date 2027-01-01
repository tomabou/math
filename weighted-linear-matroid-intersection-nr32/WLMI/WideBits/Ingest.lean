import WLMI.WideBits.Live

/-! # Acting on any input column of the masked elimination -/
noncomputable section
namespace WLMI.WideBits
open WLMI.Twin (tree Value Link base vec same inputLink inputValue asSum)
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.PivotBits WLMI.PivotBits.TraceCheck
open WLMI.ProductBits.Ordinary (Feeds handle)
variable {b h d k : ℕ} {x : V} {a : Twin.Tree}

theorem read_at {X : Type} (u : Fin h → X) (I : Link X X) (i : Fin h) :
    ((vec (Fin h) I).repr (K:=ℚ) u).read i.val = I.repr (u i) := by
  change (Value.array (fun j => I.repr (K:=ℚ) (u j))).read i.val = _
  rw [Value.read,dite_eq_left i.isLt]

def level (d b : ℕ) := budget rational d b + b + rational.loss + d

theorem feed (U : Fin h → Reduce.Vector ℚ d) (z : Reduce.Elim.Data ℚ d h) (i : Fin h)
    (hp : Cells k (handle z.1)) :
    Feeds k (tree (Reduce.Elim.actCode (K:=ℚ) (d:=d)).program)
      (.prod (handle z.1) ((vector d).repr (U i)))
      ((vector d).repr (Reduce.Elim.act z.1 (U i))) :=
  ⟨action d hp, TraceCheck.repr (p:=Reduce.Elim.actCode)
    (Twin.Proofs.WLMI.Reduce.Elim.actCode (base (@Eq ℚ))) (z.1,U i)⟩

theorem ingest (U : Fin h → Reduce.Vector ℚ d) (z : Reduce.Elim.Data ℚ d h) (i : Fin h)
    (hu : Table rational (vectors U) b)
    (hz : Table rational (Matrix.of z.1) (budget rational d b)) :
    OK (level d b) (tree (Reduce.Elim.ingestCode (K:=ℚ) (h:=h) (d:=d)).program)
      ((turn d h).repr (U,i,z)) := by
  have hp : Cells (level d b) (handle z.1) :=
    encoded (hz.relax (by unfold level; omega))
  have ha := hz.times hu
  rw [Fintype.card_fin] at ha
  apply Feeds.use (.prod (.prod ((state d h).repr z) (.nat i.val))
    ((vector d).repr (Reduce.Elim.act z.1 (U i))))
  · apply Feeds.pair
    · apply Feeds.plain
      · rfl
      · simplifyOut
        rfl
    · apply Feeds.seq (.prod (handle z.1) ((vector d).repr (U i)))
      · apply Feeds.plain
        · rfl
        · simplifyOut
          exact congrArg (Value.prod (handle z.1)) (read_at U (vector d) i)
      · exact feed U z i hp
  · exact insert d h hp (encoded_row ha i)

end WLMI.WideBits
