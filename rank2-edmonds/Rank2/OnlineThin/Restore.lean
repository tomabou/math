import Rank2.OnlineThin.Reduce

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J]
    {h : ℕ} [Field K] [DecidableEq K] {g : Gauge K} {M : Matrix I J K}
    {S U : Finset J} {q : Pool I J} {r : ℕ} {v : ℕ}
    {R : (Answer I J) K → Prop}

def row (I : Type) [Fintype I] (S : Finset J) (j : J) :
    Code (Answer I S) (Table I Scalar) :=
  reserve (S.card+1) (.tab fun i =>
    if h : j ∈ S then get .snd ⟨j,h⟩ i else .lit false)

def restore (I : Type) [Fintype I] (S : Finset J) : Code (Answer I S) (Answer I J) :=
  .pair .fst (.tab (row I S))

omit [Address I] [Address J] in
theorem restore_meets (g : Gauge K) (r : ℕ) (P : Matrix S I K) :
    Meets ((restore I S).run (height g) (r,P))
      (r,inject S P) (Fintype.card J * (3*(S.card+1) + Fintype.card I * 6 + 2)) 2 := by
  have hfst : Meets ((Code.fst (A := Index) (B := Mat S I)).run (height g) (r,P)) r 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hsnd : Reads g (Code.snd (A := Index)) (r,P) P 0 2 := ⟨rfl,le_rfl,Nat.zero_le _⟩
  have hr : Reads (A := Answer I S) g (.tab (row I S)) (r,P) (inject S P)
      (Fintype.card J * (3*(S.card+1) + Fintype.card I * 6 + 2)) 2 := by
    apply Code.tab_meets
    intro j
    apply reserve_ok
    apply Code.tab_meets
    intro i
    by_cases hj : j ∈ S
    · rw [dite_eq_left hj,injected P ⟨j,hj⟩]
      exact get_meets _ _ hsnd
    · rw [dite_eq_right hj, off P hj]
      exact ((Gives.zero (A := Answer I S) g (r,P)).meets).weaken (by decide) le_rfl
  exact (pair_meets hfst hr).weaken (by omega) (by omega)

def last (q : Pool I J) (S : Finset J) : Solve I J :=
  .seq (panel (Code.get .arg) q S) (restore I S)

omit [Address I] [Address J] in
theorem last_runs (hm : Small g h M) (hq : Solves q n w H)
    (hn : 0 < n) (hi : Fintype.card I ≤ n) (hs : S.card ≤ n) (hc : Covers M S Finset.univ) :
    Runs g (last q S) M (fun z => Pivot M z.1 z.2)
      (panelW n w + Fintype.card J * (16*n)) (panelH n h H) := by
  have hr : Reads g Code.arg M M 0 h := ⟨rfl,le_rfl,Nat.zero_le _⟩
  obtain ⟨r,P,hp,hv⟩ := panel_meets (Delivers.read hr hm) hq hn hi (hs.trans (by omega))
  exact ⟨_,(seq_meets hp (restore_meets g r P)).weaken
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
    (by unfold panelH Elim.limit; omega),pivot_inject hv hc⟩

variable [Listing I] [Listing J]

@[noinline, nospecialize] def rowEC (S : Finset J) (j : J) (hi : Listing.fee I ≤ 64) :
    EC (row I S j) basisCost 0 := by
  obtain ⟨he,hw,hp⟩ := Online.member_ok j S
  have hn : (Online.member j S).work ≤ listCost 1 (S.card+1) := by
    rw [hw,listCost,Online.limit]
    nlinarith
  have hb : (Online.member j S).val = decide (j ∈ S) := by
    exact Bool.eq_iff_iff.mpr (he.trans decide_eq_true_iff.symm)
  have hb' := (Nat.add_le_add_right hn (indexCost S.card)).trans
    (list_extra (Nat.le_succ _))
  refine fund (a:=128) (fun _ => Online.tick (Online.member j S) (indexCost S.card))
    hb hb' hp (by omega) ?_ (by decide)
  intro t ht
  cases t
  · have hz : j ∉ S := by simpa using ht.symm
    simp only [dite_eq_right hz]
    unfold basisCost
    emit_ec
  · have hz : j ∈ S := by simpa using ht.symm
    simp only [dite_eq_left hz]
    unfold basisCost
    emit_ec

@[noinline, nospecialize] def lastEC (C : UniformMM.Config) (n : ℕ) (S : Finset J)
    (hi : Listing.fee I ≤ 64) (hj : Listing.fee J ≤ 64) :
    EC (last (pool C n I J) S) basisCost 1024 := by
  have hr := EC.tab (fun j => rowEC S j hi) (by unfold basisCost;omega)
  exact ((panelEC C n S hi).seq (EC.fst.pair hr)).up (by omega)

end Rank2.OnlineThin

