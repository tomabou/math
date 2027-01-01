import FastLDMI.Arms.TJ.BuildMany.Bake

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

def empty : Many.Extended.Reply V K :=
  ⟨⟨0,fun _ => ⟨[],steps [.read,.jump,.write]⟩,fun _ _ _ => False⟩,fun _ => false⟩

theorem no_source (p : Many.Input h B s D m [] C) : s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i t
  have y := p.span (Star.unitVec K i) (by simp)
  simpa using y i t

theorem solved_empty (p : Many.Input h B s D m [] C) :
    Solved h B s D m [] C empty 3 := by
  have t := no_source p
  subst s
  let F : TF.Book V K 0 := ⟨Fin.elim0,Fin.elim0⟩
  refine ⟨0,F,Fin.elim0,?_,?_,?_,?_⟩
  · exact ⟨by simp [erased],fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun _ _ _ => by simp [blank],fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun _ _ i => Fin.elim0 i,fun _ _ i => Fin.elim0 i⟩
  · exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp [erased]⟩
  · exact fun _ _ _ i => Fin.elim0 i
  exact ⟨rfl,fun _ => by simp [empty],fun _ => by simp [empty,steps],
    fun h => False.elim h,fun i => Fin.elim0 i⟩

end BuildMany

end
end FastLDMI.Arms.TJ
