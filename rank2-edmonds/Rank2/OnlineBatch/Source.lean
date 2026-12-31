import Rank2.OnlineBatch.Single
import Rank2.Large.Fuel

/-! Record both the active coordinates and their two original indices
in one pass plus the charged linear expansion. A nonempty round also
accounts for the continuation and the next-point permutation. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Large.Batch Listing
variable {d n p m a c b k u : ℕ} {A B C : Wire} {I : Type}

structure Active (m : ℕ) where
  group : Finset (Fin m)
  lines : Finset (Line m)
  eq : lines=coords group

theorem support_price (d n p m : ℕ) : Toll (InitialData.support d n p m) m := by
  unfold InitialData.support Flow.collectAll
  refine Toll.map (Toll.weaken (Toll.gather _ _) ?_) _
  simp

@[noinline, nospecialize] def support (d n p m : ℕ) (hc : 8 ≤ c) :
    EF (InitialData.support d n p m) c 4 :=
  EF.collectSet (a:=0) (fun _ => by emit_ec) (by change 0+1+4 ≤ c;omega)

theorem support_work (S : Finset (Fin m)) : (rows S).work ≤ listCost 8 m := by
  have hn := S.card_le_univ
  rw [Fintype.card_fin] at hn
  exact le_trans (Nat.le_add_right _ 32) ((rows_work S).trans
    (four_bound 1 _ _ (by rw [coords_size];omega)))

def addRows (x : Finset (Fin m) × I) : Run (Active m × I) :=
  let r := rows x.1
  ⟨(⟨x.1,r.val,rows_eq x.1⟩,x.2),r.work,r.peak⟩

@[noinline, nospecialize] def active (d n p m : ℕ) (hc : 8 ≤ c) :
    EF' (InitialData.support d n p m) Active.group (c+8) 13 where
  run h x := chain ((support d n p m hc).run h x) addRows
  ok := by
    intro K _ _ N h x y hy
    obtain ⟨z,w,ht,hr,hc'⟩ := (support d n p m hc).ok h hy
    have hw := Toll.trace (support_price d n p m) ht
    simp only [chain,addRows,rows_peak,Nat.max_zero]
    refine ⟨z,w,ht,hr,?_⟩
    rw [Nat.add_comm _ (rows _).work]
    exact hc'.prepare hw (support_work _)
  same := fun h g x => ((support d n p m hc).same h g x).chain fun _ => ⟨rfl,rfl⟩

@[macro_inline] def resumeCode {p : Flow A B I} {f : I → Code B C}
    (e : EF p c a) (t : ∀ i, EC (f i) u k)
    (hp : AtLeast p.finish 1) (hc : c+a+k+1 ≤ u+b) (hd : c ≤ u) :
    EC (p.route f) u b where
  run h x := chain (e.run h x) (fun v => (t v.1).run h v.2)
  ok := by
    intro K _ _ N h x y hy
    obtain ⟨s,w,ht,hr,hv⟩ := e.ok h hy
    have hx := (t (e.run h x).val.1).ok h hr
    have hn := hp h y
    rw [ht.finish] at hn
    rw [ht.route]
    exact ⟨hx.rep.mono (by simp only [attach,Nat.add_assoc];exact le_rfl),
      congrArg (max _) hx.peak,hv.mount hx.paid hn hc hd⟩
  same := fun h g x => (e.same h g x).chain fun v => (t v.1).same h g v.2

end Rank2.Online.Batch
