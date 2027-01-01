import WLMI.ThreadBits.DelayCheckpoint

/-! # The concrete amortized update, on every sequence of pivot choices -/
noncomputable section
namespace WLMI.ThreadBits.Pending
open WLMI.History WLMI.Height WLMI.Delay WLMI.Gauss
open WLMI.Twin (tree Link Value)
open WLMI.PivotBits WLMI.PivotBits.Near
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k l n r b h p q t u a j : ℕ} {z : Store K r n k l} {A : Mat K r n}
    {M : MM.Product K k k l h}
    {P : MM.Product K r k k p} {Q : MM.Product K k n k q} {B : MM.Product K r n k t}

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

theorem raise {A : Mat K r n} (ha : Table C.g A a) (h : a ≤ b) : Table C.g A b := by
  obtain ⟨d,hd,hh,hx⟩ := ha
  exact ⟨d,hd,C.g.mono h hh,fun i j => C.g.mono h (hx i j)⟩

theorem bump (L : Laws C) (hk : 0 < k) (hl : 0 < l)
    (hz : Joint C.g (Stored z.1) b) (hw : Joint C.g (Values z.1) u)
    (hm : Product.On C M u b) (hp : Product.On C P u b)
    (hq : Product.On C Q u b) (hb : Product.On C B u b) :
    C.safe b (tree (Delay.bumpCode M P Q B hk hl).program) ((store C r n k l).repr z) := by
  apply C.branch
  · exact C.free rfl
  · apply C.pair
    · apply C.seq (C.free rfl)
      erw [C.out_fst]
      exact flush L hz hw hm hp hb
    · exact C.free rfl
  · apply C.branch
    · exact C.free rfl
    · apply C.pair
      · apply C.seq (C.free rfl)
        erw [C.out_fst]
        exact checkpoint L hz hw hm hp hq
      · exact C.free rfl
    · exact C.free rfl

def enlarged (C : Machine K) (a b : ℕ) :=
  let w := b+Near.rate C.g a
  w+2*(w+C.g.loss+1)

theorem step (L : Laws C) (hk : 0 < k) (hl : 0 < l)
    (hz : Joint C.g (Stored z.1) b) (ha : Table C.g A a) (hv : Active z A)
    (hu : enlarged C a b ≤ j)
    (hm : Product.On C M (enlarged C a b) j) (hp : Product.On C P (enlarged C a b) j)
    (hq : Product.On C Q (enlarged C a b) j) (hb : Product.On C B (enlarged C a b) j)
    (i : Fin r) (e : Fin n) :
    C.safe j (tree (Delay.nextCode M P Q B hk hl).program)
      (.prod ((store C r n k l).repr z) (.prod (.nat i.val) (.nat e.val))) := by
  have he : b+Near.rate C.g a ≤ j := (Nat.le_add_right ..).trans hu
  have h₁ := hz.mono ((Nat.le_add_right ..).trans he)
  have h₂ : Table C.g z.1.out j := by
    rw [Box.out,hv.left]
    exact raise ha (by unfold Near.rate at he; omega)
  have h₃ := push_bound hz ha hv (u:=z.2.1) (v:=z.2.2) rfl rfl i e
  exact Runs.use _ (perform L (y:=z) h₁ h₂ i e)
    (bump L (z:=(Delay.push z.1 z.2.1 z.2.2 i e,z.2)) hk hl
      (h₃.mono he) (Near.values h₃) hm hp hq hb)

def updateFee (C : Machine K) (F : MM.Shapes) (r a b : ℕ) :=
  let u := enlarged C a b
  u+Product.fee C F.P.rule (MM.scale r) u + Product.fee C F.Q.rule (MM.scale r) u +
    Product.fee C F.B.rule (MM.scale r) u

theorem update (L : Laws C) (F : MM.Shapes) (hr : 0 < r) (hn : r ≤ n)
    {z : Dict K r n} (hz : Joint C.g (Stored z.1) b) (ha : Table C.g A a) (hv : Active z A)
    (i : Fin r) (e : Fin n) :
    C.safe (updateFee C F r a b) (tree (Delay.updateCode (K:=K) F hr hn).program)
      (.prod ((store C r n (MM.outer r) (MM.inner r)).repr z) (.prod (.nat i.val) (.nat e.val))) := by
  exact step L (MM.outer_pos _) (MM.inner_pos _) hz ha hv
    (by unfold updateFee; dsimp only; omega)
    ((Product.middle C F hr hn).mono (by unfold updateFee; dsimp only; omega))
    ((Product.saveL C F hr hn).mono (by unfold updateFee; dsimp only; omega))
    ((Product.saveR C F hr hn).mono (by unfold updateFee; dsimp only; omega))
    ((Product.flushR C F hr hn).mono (by unfold updateFee; dsimp only; omega)) i e

end WLMI.ThreadBits.Pending
end
