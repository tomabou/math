import FastLDMI.Arms.TJ.BuildMany.Solve

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace BuildMany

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

variable {x : V} {P : List (Site V K)} {y : Many.Extended.Reply V K} {k u : ℕ}
open Gather

variable [DecidableEq K]

theorem done (d : Axis V) (p : Many.Input h B s D m l C)
    (e : s.card ≤ 2^k) :
    ∃ y q, Solve d h B k s D m C l y q ∧
      Solved h B s D m l C y (cost k) ∧ q ≤ Many.bill (cost k) s.card l.length := by
  cases l with
  | nil =>
    refine ⟨_,_,.nil,(solved_empty p).raise (by unfold cost;omega),?_⟩
    rw [no_source p,card_empty,show fee = 20 from rfl]
    simp [Many.bill,cost]
  | cons x l =>
    obtain ⟨P,a,t,w,z,b⟩ := Seed.split d p.clean p.sparse e
    have j : ∀ A ∈ P, Tree.job d h B k D m k A := by
      intro A h
      exact Tree.done d (z _ h).input
        ((card_le_card (w.march.member h).2.1).trans e) le_rfl
    obtain ⟨N,c,u,v,r⟩ := Tree.woods w.march Subset.rfl z j
    have q := Tree.turn (d:=d) w z
    have m := v.width_eq q.march
    obtain ⟨L,V,Z,u',g⟩ := Links.prepare v (l:=0) (n:=s.card) (by rw [zero_add,m])
    have y : Slice _ _ _ (sites L) := u'.symm ▸ q
    obtain ⟨o,f,x,e,a⟩ := bake d p g y
    exact ⟨_,_,.cons t u x,e.raise (by unfold cost;omega),cost_bound b r a⟩

end BuildMany

end
end FastLDMI.Arms.TJ
