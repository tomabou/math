import Rank2.UniformForest.Arrived
import Rank2.OnlineLocal.Predict

/-! Recover the exact control outcome of the ancestor table program. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Navigation
open Forest Products PathCode

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}


open Run

theorem powers (h : K → ℕ) (a : Fin m → Fin m) (n : ℕ) :
    Meets ((power m n).run h a) (above a n) (n*(m*5)) 0 := by
  induction n with
  | zero => exact ⟨rfl,Nat.zero_le _,le_rfl⟩
  | succ n ih =>
    rw [power,Nat.succ_mul]
    exact Code.seq_meets ih (square_meets _)

open Forest.Road

theorem generated (h : K → ℕ) (x : A K) (a : Fin m → Fin m) :
    Reads h (columns a) x (result a) := by
  have hb : Meets ((Code.tab (A:=A) fun i => Code.addr (a i)).run h x)
      a (m*3) 0 := by
    simpa only [Fintype.card_fin] using Code.tab_meets (w:=1) (b:=0)
      (p:=fun i => Code.addr (a i)) (h:=h) (x:=x) (v:=a)
      (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  have hh := Code.tab_meets (p:=fun n : Fin (levels m) => power m n.val)
    (h:=h) (v:=result a) (x:=a) (w:=levels m*(m*5)) (b:=0)
    fun n => (powers h a n.val).weaken (Nat.mul_le_mul_right _ n.isLt.le) le_rfl
  have he := Code.seq_meets hb hh
  exact ⟨he.1,Nat.eq_zero_of_le_zero he.2.2⟩

theorem decoded (h : K → ℕ) (x : A K) (y : ListUp m) :
    Neutral h (decode m) (x,y) y := by
  apply Neutral.collect
  intro n
  exact Neutral.collect (fun i => Scan.recoverIdx ⟨rfl,rfl⟩)

theorem compiled (h : K → ℕ) (x : A K) (a : Fin m → Fin m) :
    Neutral h (Forest.Road.compile a) x (result a) := by
  let v : Both A (Levels m (levels m)) K := (x,result a)
  obtain ⟨_,ht⟩ := decoded h x (result a)
  have hs : Trace h (.send (result a) (V:=fun _ => A) Code.fst) v 0 0
      (.send (result a) x) :=
    Trace.send (V:=fun _ => A) h v (result a) Code.fst
  have hh := ht.bind (q:=fun t => Flow.send t (V:=fun _ => A) Code.fst) hs
  have hq := generated h x a
  have he : (Code.pair .arg (columns a) |>.run h x).val = v := by
    simp only [Code.run,Run.pure,Run.bind,hq.1,v]
  change Trace h _ v _ _ _ at hh
  rw [← he] at hh
  have hr := Trace.after (a:=x) (Code.pair .arg (columns a)) hh
  exact ⟨_,by
    simpa only [Forest.Road.compile,Forest.Flow.keep,Code.run,Run.pure,Run.bind,hq.2,Nat.max_zero] using hr⟩

end Navigation
end Rank2.UniformForest
