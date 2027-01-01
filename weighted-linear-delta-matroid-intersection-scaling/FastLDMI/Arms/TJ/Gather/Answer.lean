import FastLDMI.Arms.TJ.Gather.Evaluate

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Gather

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s D : Finset V} {r : V → K} {j k : V}
    {C : V → V → K} {l : List V}
    {n c b f q : ℕ} {v : Fin n → V → K} {z : Fin n → Finset V}
    {L : List (Band (Fin n) V K)} {N : List (Loom.Block V K)}
    {J : V → Board (Fin n) K} {T : List (Fin n × Fin n)}
    {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : Fin n → Fin n → K} {S : Finset (Lane.Idx A (Fin n))}
    {a₀ : A} {a : Finset (Fin n)} {axis : Axis A}
    {W : List (Label (Lane.Idx A (Fin n)) K)}
    {o : Order (Lane.Idx A (Fin n))} {mask : ℕ → Bool}
    {F G : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

open Lane Loom Queue

variable [DecidableEq K]

def answer (d : Axis V) (s D : Finset V) (m : V → V)
    (axis : Axis A) (o : Order (Idx A (Fin n))) (π : A → V)
    (J : V → Board (Fin n) K) (H : Fin n → Fin n → K)
    (N : List (Block V K)) (W : List (Label (Idx A (Fin n)) K))
    (mask : ℕ → Bool) : Many.Extended.Reply V K :=
  ⟨⟨W.length,Coat.cover d s (erased D m s) (Coat.skip mask) (query N W),
    Fetch axis o π J H W N⟩,mask⟩

theorem good (w : Queue.Table h B s l C v z L J T π H W F)
    (u : Links h B s D m c v z 0 N L) (d : Axis V)
    (t : Names π J H z W F pick)
    (q : Shield.Repair s (erased D m s) F G mask)
    (axis : Axis A) (o : Order (Idx A (Fin n))) :
    Many.Good (answer d s D m axis o π J H N W mask).toAnswer
      (project (erased D m s) G) pick (c+9000200) n (Fintype.card A) := by
  have n := w.dim d
  have l : s.card ≤ W.length+1 := by omega
  have run := Coat.cover_runs (G:=project (erased D m s) G) d
    (filter_subset ..) l (runs w u d) (Coat.skip_cost mask)
    (fun r i => (q.mask r i).symm)
  refine ⟨rfl,fun r => (run r).1,?_,deterministic u.unique,?_⟩
  · intro r
    exact (run r).2.trans (by rw [dim w d];gcongr;omega)
  intro i
  obtain ⟨r,y,x,k⟩ := fetched w d t u axis o i
  exact ⟨r,y,x,k.trans (congrFun q.pick.symm i)⟩

theorem uniform (w : Queue.Table h B s l C v z L J T π H W F)
    (u : Links h B s D m c v z 0 N L) : Queue.Uniform B s l C F := by
  intro q a e
  obtain ⟨Q,g,k⟩ := u.tones a w.plan.scheme.slice.march
  exact w.mono g (fun j t => Loom.blended (w.plan.scheme.faces _ t)
    w.plan.scheme.slice.march (u.table j) (e j t) a g k)

end Gather

end
end FastLDMI.Arms.TJ
