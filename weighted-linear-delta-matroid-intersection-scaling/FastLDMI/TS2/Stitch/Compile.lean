import FastLDMI.TS2.Stitch.Oracle

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Stitch
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
open Numeric.Dispatch Scaling
open Recursive (Labels Space Answer PairTable)
set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {N a m h c E T n k l i b r u v f M H L C D : ℕ}
  {δ γ ε : ℝ} {p : Plant.Code} {s : Tied.Source K} {q : Rates.Factory}
  {A : PairTable m K} {w : Fin m → ℕ} {α : Labels m → K}
  {x : Recursive.Result m K} {y : Store (Space m) K}
  {P : Matrix (Space m) (Space m) K} {j : ℤ}

theorem answers_ok (v : p.Valid) (z : Gliding.Flight.Fleet q.β δ γ)
    (g : Rates.Budget (q.ordinary K N m) false N (8*m+4) E T)
    (y : s.Legal N H h c) (d : a ≤ H) (l : a ≤ N) (r : 0 < m) (j : m ≤ a) :
    Oracle.Valid (answers p q s N m) a
      (Rates.ask q.β K γ δ N h c m E T) (Oracle.all m) := by
  have I := j.trans (d.trans (Nat.le_mul_of_pos_left H (by decide : 0 < 12)))
  exact query_ok (r:=Recursive.compile (s.solver m)) (deterministic s m) (deploy p q N)
    (Recursive.supply (y m I)) (fun {_ _ _} e u α => deploy_ok v z g r (j.trans l) e u α) l
    (invoice m)


def compiler (p : Plant.Code) (v : p.Valid) (q : Rates.Factory) : Tied.Compiler where
  task := fun V K _ _ _ _ ι N s a =>
    p.weighted V K ι N a (q.weighted K N a (answers p q s N))
  det := fun V K _ _ _ _ ι N s a =>
    @v.det V K _ _ _ _ ι N a (q.weighted K N a (answers p q s N))

theorem verified (v : p.Valid) (b : q.Valid K N a h c f) (y : s.Legal N H h c)
    (d : a ≤ H) (n : 0 < N) (V : Type) [Fintype V] [DecidableEq V]
    (ι : V ≃ Fin (Fintype.card V)) (l : a ≤ Fintype.card V) (t : Fintype.card V ≤ N) :
    Tied.Verified ((compiler p v q).task V K ι N s a) N f c := by
  obtain ⟨δ,γ,E,T,z,u,r⟩ := b
  obtain ⟨e,g,i,j⟩ := r (answers p q s N) (fun m h l' =>
    answers_ok v z (u m h l') y d (l.trans t) h l')
  exact v.weighted V K ι N a e g f c _ n l t i j

theorem compiled (v : p.Valid) : Tied.Compiled := by
  intro ε h g r b
  obtain ⟨q,f,t,z⟩ := Rates.supply ε h g r b
  refine ⟨compiler p v q,f,t,?_⟩
  intro V K _ _ _ _ ι N H c s k m y a j x
  exact verified v (z K N a c s (x.trans k)) y j s V ι x k

end
end FastLDMI.TS2.Stitch
