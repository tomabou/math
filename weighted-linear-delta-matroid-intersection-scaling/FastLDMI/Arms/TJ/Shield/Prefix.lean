import FastLDMI.Arms.TJ.Shield.Repair

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

structure Equivalent (F G : TF.Book V K n) : Prop where
  pick : G.pick = F.pick
  test : ∀ r i, F.before r i → (r ⬝ᵥ G.arm i = 0 ↔ r ⬝ᵥ F.arm i = 0)

namespace Equivalent

theorem initial (a : Equivalent F G) (r : V → K) (k : ℕ) :
    (∀ i : Fin n, i.val < k → r ⬝ᵥ G.arm i = 0) ↔
    ∀ i : Fin n, i.val < k → r ⬝ᵥ F.arm i = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro v i t
      have z := ih.mp (fun j l => v j (Nat.lt_succ_of_lt l))
      exact (a.test _ _ (fun j b => z j (lt_of_lt_of_le b (Nat.le_of_lt_succ t)))).mp (v i t)
    intro v i t
    exact (a.test _ _ (fun j b => v j (lt_trans b t))).mpr (v i t)

theorem before (a : Equivalent F G) (r : V → K) (p : Fin n) :
    G.before r p ↔ F.before r p := a.initial r p.val

theorem start (a : Equivalent F G) (r : V → K) (p : Fin n) :
    G.starts r p ↔ F.starts r p := by
  rw [Book.starts,Book.starts,a.before]
  exact and_congr_right fun h => not_congr (a.test _ _ h)

theorem silent (a : Equivalent F G) (r : V → K) : G.silent r ↔ F.silent r := by
  have g := a.initial r n
  exact ⟨fun e i => g.mp (fun i _ => e i) _ i.isLt,
    fun e i => g.mpr (fun i _ => e i) _ i.isLt⟩

theorem rule (a : Equivalent F G) (p : F.Rule h B A) : G.Rule h B A :=
  ⟨p.clean,p.active,p.count,fun _ g => p.miss _ ((a.silent _).mp g),
    fun _ _ g => by rw [a.pick];exact p.first _ _ ((a.start ..).mp g)⟩

theorem accepts (a : Equivalent F G) (p : Fin n) :
    Shield.accepts D G p ↔ Shield.accepts D F p :=
  exists_congr fun r => and_congr_right fun _ => a.start _ _

theorem audit (a : Equivalent F G) (b : Audit D F u) :
    Audit D G u := fun i => (b i).trans (a.accepts i).symm

theorem trans {L : TF.Book V K n} (a : Equivalent F G) (b : Equivalent G L) :
    Equivalent F L :=
  ⟨b.pick.trans a.pick,fun r i e => (b.test _ _ ((a.before ..).mpr e)).trans (a.test _ _ e)⟩

end Equivalent

theorem Repair.equivalent (a : Repair s D F G u) : Equivalent F G :=
  ⟨a.pick,fun r i e => by rw [a.diag i _ e]⟩

end Shield

end
end FastLDMI.Arms.TJ
