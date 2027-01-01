import FastLDMI.TS2.Fetch.Set

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Fetch

open Dag
variable {n : ℕ} {K : Type} [Field K] [DecidableEq K] {k c : ℕ}
    {M : Fin n → Symbol (Fin n) K} {s t a w : Finset (Fin n)}
    {x : Symbol (Fin n) K} {u : List (Mark (Fin n) K)}
    {T : List (Fin n × Fin n)} {S : List (Script (Fin n) K)}
    {C : Dag.Board (Fin n) K}
variable {P : Script (Fin n) K} {i : Fin n} {v : Fin n × Fin n}
    {l : List (Dag.Label (Fin n) K)} {d : List (Key n)}

open TF
variable {V : Type} {U : List (Entry V K)} {E : Engine V K} {q : List V}
    {D F : List (List V)} {m b : ℕ}

variable [Fintype V] [DecidableEq V] {h : V → V} {B : Matrix V V K}
    {A : Site V K} {Y : List (Band (Fin n) V K)}
    {r : Fin n → V → K} {z : Fin n → Finset V}
    {G : Book V K l.length} {o : Order (Fin n)} {o' : AxesOrder}

theorem gather_available
    (f : ∀ i : Fin d.length, ∃ q k, Collect (insert (d.get i).1 (d.get i).2) 0 U q k) :
    ∃ D k, Gather U d D k := by
  induction d with
  | nil => exact ⟨_,_,.nil⟩
  | cons i d ih =>
    obtain ⟨q,k,t⟩ := f ⟨0,by simp⟩
    obtain ⟨D,b,v⟩ := ih (fun j => by simpa using f ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩)
    exact ⟨_,_,.cons t v⟩

theorem usable (v : List.Forall₂ (Correct (symbols C)) l d)
    (o : Order (Fin n)) (k : ℕ) (a : k < l.length) (b : k < d.length) :
    (d.get ⟨k,b⟩).1 = (l.get ⟨k,a⟩).1.2 ∧
    ∃ t, Recover o C (l.get ⟨k,a⟩) (d.get ⟨k,b⟩).2 t := by
  obtain ⟨e,_,u⟩ := v.get a b
  obtain ⟨_,z⟩ := u.run o
  exact ⟨e,_,.start z⟩

theorem full (p : Pack h B c r z 0 U Y) (f : TF.Complete h B A r z Y C T l G)
    (v : List.Forall₂ (Correct (symbols C)) l d) :
    ∃ D k, Gather U d D k := by
  apply gather_available
  intro i
  have e : i.val < l.length := by rw [v.length_eq];exact i.isLt
  obtain ⟨w,_,b⟩ := usable v (standardOrder n) i.val e i.isLt
  obtain ⟨_,s⟩ := f.path b
  exact p.collect s (fun j _ => by rw [w])

def lookup (D : List (List V)) (i : ℕ) (q : List V) (t : ℕ) :=
  ∃ e : i < D.length, q = D.get ⟨i,e⟩ ∧ t = steps [.read,.read,.jump,.read,.write]

def table (U : List (Entry V K)) (l : List (Dag.Label (Fin n) K)) (D : List (List V)) :
    Engine V K := ⟨l.length,applyAll U l,lookup D⟩

theorem lookup_valid (v : List.Forall₂ (Correct (symbols C)) l d) (g : Gather U d D b)
    (i : Fin l.length) (q : List V) (t : ℕ) (a : lookup D i.val q t) :
    ∃ k, Retrieve U (standardOrder n) C l i.val q k := by
  obtain ⟨e,rfl,_⟩ := a
  have w : i.val < d.length := by rw [← v.length_eq];exact i.isLt
  obtain ⟨_,z⟩ := g.entry w e
  obtain ⟨k,_,r⟩ := usable v (standardOrder n) i.val i.isLt w
  rw [k] at z
  exact ⟨_,.atIndex r z⟩

end Fetch

end
end FastLDMI.TS2
