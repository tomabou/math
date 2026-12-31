import Rank2.OnlineLocal.Serial
import Rank2.OnlineLocal.Survey
import Rank2.OnlineLocal.Iterate

/-! Dense iteration over ordinal addresses. No list is sorted or
constructed at runtime. When the body has a mandatory operation we
absorb the loop frame, otherwise the cost of each frame is shown. -/
set_option autoImplicit false
namespace Rank2.Online.EC
open OnlineLocal Numbered
variable {A B C : Wire} {I : Type} {p : I → Code A A} {n c b : ℕ}

theorem Pays.loop (h : ∀ i, Pays (p i) 1) (l : List I) :
    Pays (Code.loop p l) l.length := by
  induction l with
  | nil => unfold Pays; intros;exact Nat.zero_le _
  | cons i l ih =>
    intro K _ _ t x
    rw [Code.loop,Code.run,Run.bind_work,List.length_cons,Nat.add_comm l.length]
    exact Nat.add_le_add (h i K t x) (ih K t _)

theorem Pays.first {q : Code A B} (h : Pays q n) (r : Code B C) : Pays (.seq q r) n := by
  intro K _ _ t x
  rw [Code.run,Run.bind_work]
  exact (h K t x).trans (Nat.le_add_right ..)

theorem Pays.last {q : Code B C} (h : Pays q n) (r : Code A B) : Pays (.seq r q) n := by
  intro K _ _ t x
  rw [Code.run,Run.bind_work]
  exact (h K t _).trans (Nat.le_add_left ..)

@[macro_inline] def through (e : ∀ i, EC (p i) c b) (f : Fin n → I) :
    EC (Code.loop p (List.ofFn f)) c (n*(b+1)+1) := by
  let t := spanLoop f (P:=fun l => EC (Code.loop p l) c (l.length*(b+1)+1))
    (fun _ => by rw [Code.loop,List.length_nil,Nat.zero_mul];exact EC.arg)
    (fun i l ih => by
      rw [Code.loop,List.length_cons,Nat.succ_mul]
      exact ((e i).seq (ih ())).pad (by omega)) n le_rfl
  rw [suffix_all,List.length_ofFn] at t
  exact t

@[macro_inline] def throughPaid (e : ∀ i, EC (p i) c b) (f : Fin n → I)
    (hp : ∀ i, Pays (p i) 1) :
    EC (Code.loop p (List.ofFn f)) (c+b+1) 1 := by
  have hw := Pays.loop hp (List.ofFn f)
  rw [List.length_ofFn] at hw
  refine (through e f).transfer hw (by omega) ?_
  rw [show c+b+1-c = b+1 by omega,Nat.mul_comm n]

variable [Fintype I] [Address I] [Numbered I] [InOrder I]

@[macro_inline] def allOf (e : ∀ i, EC (p i) c b) :
    EC (Code.loop p (ordered Finset.univ)) c (size I*(b+1)+1) :=
  (through e (code (I:=I)).symm).relabel (by rw [InOrder.listed])

@[macro_inline] def allPaid (e : ∀ i, EC (p i) c b) (hp : ∀ i, Pays (p i) 1) :
    EC (Code.loop p (ordered Finset.univ)) (c+b+1) 1 :=
  (throughPaid e (code (I:=I)).symm hp).relabel (by rw [InOrder.listed])

end Rank2.Online.EC
