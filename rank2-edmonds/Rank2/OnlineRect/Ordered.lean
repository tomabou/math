import Rank2.OnlineMatrix.Scatter
import Rank2.Online.Tab

set_option autoImplicit false
namespace Rank2.OnlineRect
open Online Online.Ordinal

variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {X : Type} [Address I] (v : Names I)

theorem scatter_same {f g : Fin v.n → Run X} (h : ∀ i, Same (f i) (g i)) :
    Same (v.scatter f) (v.scatter g) := by
  have hs := @Store.same_build _ _ v.keys _ v.positions_ok.2.1 v.positions_ok.2.2.1 _ _ h
  exact ⟨by simp only [Names.scatter,Names.alloc,hs.1],
    congrArg (fun w => w+v.positions.work+24) hs.2⟩

variable [Fintype I]

theorem scatter_peak (f : Fin v.n → Run X) :
    (v.scatter f).peak = Finset.univ.sup (fun i : I => (f (v.eqv.symm i)).peak) := by
  change (v.alloc f).peak = _
  rw [show (v.alloc f).peak = _ from
    @Store.peak_build _ _ v.keys _ v.positions_ok.2.1 v.positions_ok.2.2.1 f]
  refine le_antisymm (leafPeak_le.mpr (fun i _ => ?_))
    (Finset.sup_le (fun i _ => leafPeak_le.mp le_rfl _ (v.positions_ok.2.2.1 _)))
  simpa using Finset.le_sup (f:=fun i : I => (f (v.eqv.symm i)).peak) (Finset.mem_univ (v.eqv i))

theorem scatter_work (f : Fin v.n → Run X) :
    (v.scatter f).work ≤ (∑ i : I, (f (v.eqv.symm i)).work) + listCost 1 (Fintype.card I) := by
  have h := @Store.work_build _ _ v.keys _ v.positions_ok.2.1 v.positions_ok.2.2.1 f
  have he : v.positions.val.toFinset = Finset.univ := by
    ext; simp [v.positions_ok.2.2.1]
  have hs : leafWork f v.positions.val = ∑ i : I, (f (v.eqv.symm i)).work := by
    have hn : v.positions.val.Nodup := by
      let _ := v.keys
      exact v.positions_ok.2.1.nodup
    rw [leafWork,← List.sum_toFinset _ hn,he]
    exact (v.eqv.symm.sum_comp fun i => (f i).work).symm
  change (v.alloc f).work ≤ leafWork f v.positions.val + 256 * limit v.positions.val.length *
    v.positions.val.length + 24 at h
  rw [hs,v.positions_ok.1] at h
  have ht := v.positions_ok.2.2.2
  change (v.alloc f).work + v.positions.work + 24 ≤ _
  rw [← v.count,listCost,Nat.one_mul,Nat.mul_succ, Nat.mul_assoc 512]
  have hk : 1 ≤ limit v.n := by unfold limit; omega
  have hm := Nat.mul_le_mul_right v.n hk
  rw [Nat.mul_assoc 256] at h
  omega


theorem scatter_sim {f : Fin v.n → Run (Storage B K)} {g : I → Run (B K)}
    (h : ∀ i, Sim N c a B (f i) (g (v.eqv i))) (hc : a+1 ≤ c) :
    Sim N c 1 (Table I B) (v.scatter f) (Run.tab g) := by
  have ht (i : I) : Sim N c a B (f (v.eqv.symm i)) (g i) := by
    simpa only [Equiv.apply_symm_apply] using h (v.eqv.symm i)
  let w := fun i => (g i).work
  refine ⟨⟨?_,fun i => ?_⟩,?_,?_⟩
  · refine (v.scatter_depth f).trans (limit_mono ?_)
    rw [v.count]
    exact (card_mass w).trans (Nat.le_add_left _ N)
  · rw [Names.scatter_inv]
    exact (ht i).rep.mono (Nat.add_le_add_left (le_mass w i) _)
  · rw [scatter_peak]
    simp only [Run.tab,(ht _).peak]
  · exact Credit.tab (fun i => (ht i).paid) hc (scatter_work v f)

@[macro_inline] def namedTab {p : I → Code A B} (e : ∀ i, EC (p (v.eqv i)) c a)
    (hc : a+1 ≤ c) : EC (.tab p) c 1 where
  run h x := v.scatter (fun i => (e i).run h x)
  ok := fun h _ _ hx => scatter_sim v (fun i => (e i).ok h hx) hc
  same := fun h g x => scatter_same v (fun i => (e i).same h g x)

theorem index_cost [Listing I] :
    (Names.index I).work ≤ listCost (Listing.fee I+1) (Fintype.card I) := by
  simp only [Names.index,(drain_spec _ _).2.1]
  have h := Listing.work (I:=I)
  rw [← Listing.length]
  unfold listCost at h ⊢
  rw [Nat.succ_mul (Listing.fee I)]
  have hh : 32 ≤ 512*limit (Listing.make (I:=I) ()).val.length := by unfold limit;omega
  have := Nat.mul_le_mul_right ((Listing.make (I:=I) ()).val.length+1) hh
  omega

end Rank2.OnlineRect

