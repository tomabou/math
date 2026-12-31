import Rank2.Forest.Answer
import Rank2.Forest.FailCount

/-! One joint materialization suffices to finish every new seal. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Draft
open Internal Circuit Palette Component Code Run
open scoped Classical

variable {m p w h : ℕ} {K : Type} [Field K]
    {A : Wire} {g : Gauge K} {x : A K} {Y : Memory m p} {J : Journal Y}
    {P : Draft J} {F : P.Review}
    {C : Mid m K} {R : EntryTable m p K} {v u z : Probe p K}
    {q : Depot A m (Channel p) Unit} {pay : ℕ → ℕ}
    {a : Fin m → K}

def scope (F : P.Review) := areas (fun i => (F i).needed) (failures F).toList

theorem scope_le (F : P.Review) : count (scope F) ≤ 2*(failures F).card := by
  rw [scope,← Finset.length_toList]
  apply areas_bound
  intro i _
  cases F i with
  | pair i j d hi hj => exact pair_count ..
  | _ => simp [Challenge.needed,count]

theorem covered (F : P.Review) (i : P.Nodes) : Inside (F i).needed (scope F) := by
  cases he : (F i).failed
  · revert he
    cases F i <;> simp [Challenge.failed,Challenge.needed,Inside]
  · exact area_in (f := fun i => (F i).needed) (l := (failures F).toList)
      (j := i) (by simp [failures,he])

theorem Reviewed.wanted (hf : P.Reviewed C R v F) (i : P.Nodes)
    (hi : (F i).failed = true) : P.available i := by
  by_contra hh
  rw [(hf i).2 hh] at hi
  contradiction

abbrev Layout (A : Wire) (F : P.Review) :=
  Both A (Strips m (count (scope F)) (Channel p))

def bank (A : Wire) (F : P.Review) :
    Bank (Layout A F) (Line (count (scope F))) (East m (Channel p)) :=
  Code.get (.seq .snd .snd)

def finish (q : Depot A m (Channel p) Unit) (F : P.Review) :
    Select A (P.Nodes → Option (Fin p)) :=
  .aux (q.showAt (scope F))
    (Flow.collect fun i => Challenge.answer _ (bank A F) (F i) (covered F i))

theorem finished [DecidableEq K] (hq : Delayed g q x (Board.place C R u z) a w h pay)
    (hf : P.Reviewed C R v F) :
    Selects g (finish q F) x (answers F R)
      (pay (count (scope F)) + (failures F).card * (p*23)) (4*h+7) := by
  let σ := points (scope F)
  let X := Board.place C R u z
  have hn : Delivers g (bank A F) (x,strips X σ) (X.rightStrip σ) 4 h :=
    Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ (hq.measured.east _)
  have hh (i : P.Nodes) :
      Selects g (Challenge.answer _ (bank A F) (F i) (covered F i)) (x,strips X σ)
        ((F i).Has R) (Challenge.work p (F i)) (4*h+7) := by
    by_cases hi : P.available i
    · exact Challenge.answered hn ⟨v,(hf i).1 hi⟩ _
    have ht {a : Challenge (P.shape i) p} (he : a = .pass)
        (hs : Inside a.needed (scope F)) :
        Selects g (Challenge.answer _ (bank A F) a hs) (x,strips X σ)
          (a.Has R) (Challenge.work p a) (4*h+7) := by
      subst a
      exact Selects.label trivial
    exact ht ((hf i).2 hi) _
  have ht := Selects.collect
    (F := fun i => Challenge.answer _ (bank A F) (F i) (covered F i))
    (v := fun i => Challenge.work p (F i))
    (U := fun i => (F i).Has R) hh
  simp only [Challenge.work,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at ht
  exact (Selects.aux (hq.get _) ht).weaken le_rfl (by omega)

end Rank2.Forest.Draft
