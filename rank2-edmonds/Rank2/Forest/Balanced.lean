import Rank2.Forest.Flat

/-! Quadratic implementation of the balanced case. The parent order
is built from scalar comparisons. Each test uses four vertices from
two tree edges and produces a restriction witness on failure. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Internal Frag Scan
open Internal.Cut (SelectV PrimeReply)
open Internal.Star (TableW)

variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h : ℕ}
    {W : Cells m K} {z : Fin d → K} {τ p q σ : Fin m → Fin m}
    {T : Tariff m} {E : Supply d m} {need : Bool}

namespace Flat
open Atomic

def cancel (Y : Code (Rooted d m) (TableW m)) (i j : SelectV (Rooted d m) m) :=
  Code.isZero (((getQ Y i j).sub (getQ Y j j)).add ((getQ Y j i).sub (getQ Y i i)))

theorem cancel_iff (Y : Code (Rooted d m) (TableW m)) (i j : SelectV (Rooted d m) m)
    (x : Rooted d m K) :
    val (cancel Y i j) x = true ↔ skewDefect (val Y x) (val i x) (val j x) = 0 := by
  rw [cancel,val_isZero,decide_eq_true_eq]
  rfl

def errorF (d m : ℕ) (i j k l : SelectV (Rooted d m) m) : Code (Rooted d m) Flag :=
  let Y := rowT d m
  both (Atomic.edge Y i k) (both (Atomic.edge Y l j) (both (cancel Y i l) (both (cancel Y k j)
    (both (cancel Y k l) (opposite (cancel Y i j))))))

def test (d : ℕ) (a : Scan.Index m) :=
  let t := a.2.2
  errorF d m (vertex d a t.1) (vertex d a t.2.1) (vertex d a t.2.2.1) (vertex d a t.2.2.2)

theorem budget {i j k l : SelectV (Rooted d m) m}
    (hi : cap i ≤ 5) (hj : cap j ≤ 5) (hk : cap k ≤ 5) (hl : cap l ≤ 5) :
    cap (errorF d m i j k l) ≤ 65536 := by
  simp only [errorF,cancel,rowT,Scan.row,Atomic.edge,both,opposite,getH,getQ,box,
    Code.get,Code.atIdx,Code.add,Code.sub,cap]
  omega

theorem test_ok (hr : Ready g h z W) (p q σ τ : Fin m → Fin m) (a : Scan.Index m) :
    Tests g (test d a) (((z,W),p,q),σ,τ) (issue W τ a) 65536 (roof 65536 h) := by
  apply Atomic.test (low_tree hr p q σ τ)
  · exact budget (vertex_cap ..) (vertex_cap ..) (vertex_cap ..) (vertex_cap ..)
  unfold test errorF
  rw [val_both,edge_iff,val_both,edge_iff,val_both,cancel_iff,val_both,cancel_iff,
    val_both,cancel_iff,val_opposite,cancel_iff,vertex_eq,vertex_eq,vertex_eq,vertex_eq]
  rfl

def respond (o : Fin m) (a : Scan.Index m) : TestTree d m :=
  let t := a.2.2
  address (vertex d a t.1) (fun i =>
    address (vertex d a t.2.1) (fun j =>
      address (vertex d a t.2.2.1) (fun k =>
        address (vertex d a t.2.2.2) (fun l => quadruple i j k l) o)
        o) o) o

theorem respond_ok (hr : Ready g h z W) (hw : Standard W) (hb : Balanced W)
    (o : Fin m) {a : Scan.Index m} (he : issue W τ a) :
    Executes T g h 5 (respond o a) (((z,W),p,q),σ,τ) (Check W (slots need) (Sound W)) := by
  have hl := low_tree hr p q σ τ
  have hv (t : Fin 4) := vertex_eq z W p q σ τ a t
  have hk (t : Fin 4) : cap (vertex d a t) ≤ 256 := (vertex_cap ..).trans (by decide)
  unfold respond
  dsimp only
  apply dispatched (n := 4) hl (hv a.2.2.1) (hk _) o
  apply dispatched (n := 3) hl (hv a.2.2.2.1) (hk _) o
  apply dispatched (n := 2) hl (hv a.2.2.2.2.1) (hk _) o
  apply dispatched (n := 1) hl (hv a.2.2.2.2.2) (hk _) o
  exact four _ _ _ _ ((by decide : 4 ≤ 5).trans (five_slots need))
    (fun _ hm hi hj hk hl => Error.reject hw hb he hm hi hj hk hl)

def play (o : Fin m) : TestTree d m :=
  Frag.seek (test d) (respond o) (pass o)

theorem play_ok {μ : Fin m → ℕ} {o : Fin m} (hr : Ready g h z W)
    (hw : Standard W) (hb : Balanced W) (hs : Planted W o τ μ) :
    Executes T g h 261 (play o) (((z,W),p,q),σ,τ) (Check W (slots need) (Sound W)) := by
  have h₁ : roof 65536 h ≤ T.horizon 261 h := (T.static (by decide : 65536 ≤ allowance)).trans
    (T.slope _ (by decide : 1 ≤ 261))
  have h₂ : T.horizon 5 h ≤ T.horizon 261 h := T.slope _ (by decide)
  have ht : T.limit 261 = T.limit 256 + T.limit 5 := T.limit_add 256 5
  rw [Executes,ht]
  apply Yields.weaken _ (Nat.add_le_add_right (issue_time T) _) le_rfl
  apply Yields.seek (fun a => (test_ok hr p q σ τ a).weaken le_rfl h₁)
  · intro a he
    exact Yields.weaken (respond_ok hr hw hb o he) le_rfl h₂
  intro he
  exact Yields.weaken (accept o (sound hw hb hs he) (T:=T) (h:=h))
    (Nat.mul_le_mul_right _ (by decide : 1 ≤ 5)) (T.slope _ (by decide : 1 ≤ 261))

end Flat

def balanced (_need : Bool) (E : Supply d m) : Scan.Task d m :=
  .keep (refs E.o) (.keep (Scan.order d E.o) (Flat.play E.o))

omit [DecidableEq K] in
theorem balanced_length : (1:ℕ) + (1 + 261) ≤ 1000 := by decide

theorem balanced_ok (_ha : Available E T need) (hr : Ready g h z W) (hw : Standard W)
    (hg : Naji.Prime (Edge W)) (_hn : Cut.NoCenter W) (hb : Balanced W) :
    Executes T g h 1000 (balanced need E) (z,W) (Check W (slots need) (Sound W)) := by
  apply Executes.mono _ balanced_length
  apply (refs_ok T hr hg E.o).keep
  rintro ⟨p,q⟩ _ _
  apply (order_ok (T := T) (hr.raised T 1) hg p q E.o).keep
  rintro ⟨σ,τ⟩ ⟨μ,hp⟩ _
  exact Flat.play_ok ((hr.raised T 1).raised T 1) hw hb hp.toPlanted

end Rank2.Prime

