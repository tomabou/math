import FastLDMI.Arms.TJ.Gather.Fetch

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

theorem dim (w : Queue.Table h B s l C v z L J T π H W F) (d : Axis V) :
    W.length = n := by rw [w.dim d,← w.plan.dim,Fintype.card_fin]

theorem collect {t : Finset (Fin n)} {E : List (Slot V K)}
    (u : Links h B s D m c v z 0 N L) (a : March h B s (sites L) ∅)
    (r : Virtual B v L t E) :
    ∃ q k, Collect t 0 (Loom.flat N) q k ∧ q.Nodup ∧ q.toFinset = gather z t ∧
      k ≤ (c+100)*n^2+3 := by
  obtain ⟨U,b,y⟩ := u.reference
  obtain ⟨q,k,w⟩ := b.collect r (w:=t) (fun _ _ => Iff.rfl)
  obtain ⟨l,p,o⟩ := b.collected r (fun _ _ => Iff.rfl) a w
  have x := b.end_eq
  rw [zero_add] at x
  rw [x] at o
  exact ⟨q,k,y.symm.collect w,l,p,o⟩

theorem fetched [DecidableEq K] (w : Queue.Table h B s l C v z L J T π H W F)
    (d : Axis V) (y : Names π J H z W F pick)
    (u : Links h B s D m c v z 0 N L)
    (axis : Axis A) (o : Order (Idx A (Fin n))) (e : Fin W.length) :
    ∃ q, Scaling.Task.Under (Fetch axis o π J H W N) e.val (q,pick e)
      (Many.bill (c+9000200) n (Fintype.card A)) ∧
      q.Nodup ∧ q.toFinset = F.pick e := by
  obtain ⟨x,a,i,t,p,b,r,l,k,E,z⟩ := w.recover d y o e
  rw [Fintype.card_fin] at b
  obtain ⟨q,j,h,m,f,g⟩ := collect u w.plan.scheme.slice.march z
  rw [r]
  refine ⟨q,⟨_,.run p (by rw [found]) l ?_,fetch_bound (access_le (dim w d)) b g⟩,m,?_⟩
  · rw [found];exact h
  rw [f,k,gather_insert,TF.decode,union_comm]

end Gather

end
end FastLDMI.Arms.TJ
