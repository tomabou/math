import WLMI.ThreadBits.PanelFlush
/-! # Guarded insertion into the current journal -/
noncomputable section
namespace WLMI.ThreadBits.Panels
open WLMI.History WLMI.Height WLMI.Panel WLMI.Gauss WLMI.Model
open WLMI.PivotBits WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b τ l j m r a : ℕ} {x : V} {B : Pack K n d k} {H : Press K l n d k τ}
    {α : Weave.Good K l} {w : Base K n d} {z : Journal K n d k}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

abbrev post (C : Machine K) (n d : ℕ) (hk : 0 < k) :=
  domainOf (Twin.Proofs.WLMI.Panel.entryCode C.link (n:=n) (d:=d) hk)

theorem doEntry (hk : 0 < k) (h : Joint C.g (Values z.B) b)
    (i : Fin n) (e : Fin (n+n)) (v : ℕ) :
    C.safe (fee C.g k b) (tree (entryCode (K:=K) (n:=n) (d:=d) hk).program)
      ((post C n d hk).repr (z,i,e,v)) := by
  apply C.pair _ (C.free rfl)
  apply C.seq (C.free rfl)
  threadOut C
  erw [C.repr (p:=Panel.tipCode hk)
    (Twin.Proofs.WLMI.Panel.tipCode C.link hk) z.count]
  exact push h (tip hk z.count) i e v

omit [DecidableEq K] in
theorem held {g : Gauge K} (ht : Steps w k B m) (hb : Joint g (BaseCells w) b) (h : m ≤ 2*d) :
    Joint g (Values B) (cost g n d k b d) := by
  have x := (ht.factors hb).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right (stepCost g (chartCost g n d b)) h) b)
  have y := (ht.records hb h).mono
    (Nat.mul_le_mul_right (recordRate g k (chartCost g n d b) b (2*d)) h)
  exact (x.both y).both ((joint_cells _).mpr (ht.table hb))

theorem Ready.put (hp : Ready C α H (cost C.g n d k a d) j) (hk : 0 < k)
    (hfee : fee C.g k (cost C.g n d k a d) ≤ j)
    (hb : Joint C.g (BaseCells w) a) (hz : Safe w z)
    {i : Fin n} {e : Fin (n+n)} (hf : permitted z i e = true) (v : ℕ) :
    C.safe j (tree (putCode H hk).program)
      (.prod ((Shape.letters C l).repr α.val) ((post C n d hk).repr (z,i,e,v))) := by
  apply C.seq
  · apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    threadOut C
    exact C.mono (doEntry hk (hz.height hb) i e v) hfee
  · obtain ⟨p,_,hl,ht⟩ := hz.trace
    have hs : span z + 2 ≤ d := (permit_iff.mp hf).1
    have hn := held (accepted hz.buffer hf ht hk v) hb (by omega)
    simp only [Build.meter]
    threadOut C
    erw [C.repr (p:=entryCode hk) (Twin.Proofs.WLMI.Panel.entryCode C.link hk) (z,i,e,v)]
    exact hp.roll (z:=entry hk z i e v) hn

end WLMI.ThreadBits.Panels
end
