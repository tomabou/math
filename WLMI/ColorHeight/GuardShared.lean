import WLMI.ColorHeight.GuardRaise
import WLMI.ColorHeight.TimeRapid
import WLMI.ThreadBits.RapidFinish

/-! # An invariant for all digits on the very same arbitrary tape

The first table follows one pivot trace across all calls. Before each
call the second table can be certified from scratch using its unit columns.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits.Normal
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Layer Model LV
open WLMI.Twin (tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {r n k b t u N l h a m : ℕ} {J : Rapid.Kit K r n N h a l}
    {M : MM.Shapes}
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def Fit (A : Mat K r n) (v : Stage K r n) : Prop :=
  PivotBits.Trace A (Matrix.of v.2.2.tab.1.1) ∧ UnitColumns (Matrix.of v.2.2.tab.2.1)

def applyAt (J : Rapid.Kit K r n N h a l) (M : MM.Shapes) (u : Stage K r n) (ξ : Bits N l) :
    Stage K r n := (u.1,u.2.1,((Rapid.refineCode J M).run ((u.2.1.1,ξ),u.2.2)).1)

theorem apply_value (f : Cmd K (Rapid.Raw K r n N l) (Config K r n))
    (u : Stage K r n) (ξ : Bits N l) :
    ((Rapid.digitCmd f).run (u,ξ)).1 =
      (u.1,u.2.1,(f.run ((u.2.1.1,ξ),u.2.2)).1) := by
  have he := ((Rapid.toRaw (K:=K)).spec (u,ξ)).1
  simp only [Rapid.digitCmd,Cmd.run,addCost,he]

theorem applied (J : Rapid.Kit K r n N h a l) (M : MM.Shapes)
    (u : Stage K r n) (ξ : Bits N l) :
    ((Rapid.applyDigit J M).run (u,ξ)).1 = applyAt J M u ξ :=
  apply_value (Rapid.refineCode J M) u ξ

theorem chain_value {X Y Z : Type} (p : Trial K N l X Y) (f : Trial K N l Y Z) (x : X)
    (ξ : Bits N l) : ((LV.chain p f).run (x,ξ)).1 = (f.run ((p.run (x,ξ)).1,ξ)).1 := rfl

theorem pure_value {X Y : Type} {g : X → Y} (p : Build K g b) (x : X) (ξ : Bits N l) :
    ((LV.pureCmd p.program).run (x,ξ)).1 = g x := (p.spec x).1

theorem seed_value (J : Rapid.Kit K r n N h a l) (M : MM.Shapes) (B : Normalize.Builder K r n m)
    (x : Signed K r n) (ξ : Bits N l) :
    ((Rapid.allDigits J M B 0).run (x,ξ)).1 = applyAt J M (startStage x) ξ := by
  rw [Rapid.allDigits,Rapid.initial,chain_value,pure_value,applied]
  rfl

theorem next_value (J : Rapid.Kit K r n N h a l) (M : MM.Shapes) (B : Normalize.Builder K r n m)
    (x : Signed K r n) (ξ : Bits N l) (i : ℕ) :
    ((Rapid.allDigits J M B (i+1)).run (x,ξ)).1 =
      applyAt J M (nextStage B ((Rapid.allDigits J M B i).run (x,ξ)).1) ξ := by
  rw [Rapid.allDigits,chain_value,Rapid.extra,chain_value,pure_value,applied]
  rfl

theorem turn (L : Laws C)
    (hp : RapidChecks.Ready C J M (PivotBits.budget C.g r b) (RapidChecks.count r n) k)
    (ht : Ticks (Rapid.refineCode J M) t)
    {A : Mat K r n} (ha : Table C.g A b)
    (v : Stage K r n) (hv : Fit A v) (ξ : Bits N l) :
    RunAt C k t (Rapid.refineCode J M) v ξ ∧ Fit A (applyAt J M v ξ) := by
  have hf : Table C.g (Matrix.of v.2.2.tab.1.1) (PivotBits.budget C.g r b) := by
    simpa only [Fintype.card_fin] using hv.1.bound ha
  obtain ⟨hc,hl,hr⟩ := hp.refine L ((v.2.1.1,ξ),v.2.2) hf (hv.2.table C.g _)
  exact ⟨⟨hc,ht _⟩,trace_trans hv.1 hl,hv.2.trace hr⟩

theorem next_fit (S : MM.Square) (hr : 0 < r) (hn : r ≤ n)
    {A : Mat K r n} {v : Stage K r n} (hv : Fit A v) :
    Fit A (nextStage (Layer.method S hr hn) v) :=
  ⟨hv.1,hv.2.method S hr hn (complement (newWeights v.1 v.2.1).1 v.2.2.2)⟩

theorem shared (L : Laws C)
    (hp : RapidChecks.Ready C J M (PivotBits.budget C.g r b) (RapidChecks.count r n) k)
    (ht : Ticks (Rapid.refineCode J M) t)
    (S : MM.Square) (hr : 0 < r) (hn : r ≤ n) (hs : fee C S r ≤ k)
    (x : Signed K r n) (ha : Table C.g (Matrix.of x.2.1) b)
    (hb : UnitColumns (Matrix.of x.2.2.1)) (ξ : Bits N l) (i : ℕ) :
    Shared C k t J M (Layer.method S hr hn) i x ξ := by
  let A := Matrix.of x.2.1
  let B := Layer.method (K:=K) S hr hn
  have first := turn L hp ht ha (startStage x) ⟨.start,hb⟩ ξ
  have fit (j : ℕ) : Fit A ((Rapid.allDigits J M B j).run (x,ξ)).1 := by
    induction j with
    | zero => rw [seed_value]; exact first.2
    | succ j ih =>
      rw [next_value]
      exact (turn L hp ht ha _ (next_fit S hr hn ih) ξ).2
  refine ⟨first.1,?_⟩
  intro j _
  exact ⟨C.mono (raise L S hr hn _ (fit j).2) hs,
    (turn L hp ht ha _ (next_fit S hr hn (fit j)) ξ).1⟩

end WLMI.ThreadBits.Digits.Normal
