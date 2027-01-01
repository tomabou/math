import FastLDMI.TS2.Fetch.Tree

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

theorem Gather.same (h : UniqueEntries U) (p : Gather U d D c) (r : Gather U d F b) :
    D = F ∧ c = b := by
  induction p generalizing F b with
  | nil => cases r;exact ⟨rfl,rfl⟩
  | cons z _ ih =>
    cases r with
    | cons x y =>
      obtain ⟨rfl,rfl⟩ := z.same x (fun _ n => h _ n)
      obtain ⟨rfl,rfl⟩ := ih y
      exact ⟨rfl,rfl⟩

theorem Weave.static (y : UniqueEntries U) {E' : Engine V K} (a : Weave o C T U E m)
    (b : Weave o C T U E' c) : E = E' ∧ m = c := by
  cases a with
  | store p r =>
    cases b with
    | store q s =>
      obtain ⟨rfl,rfl⟩ := p.same q
      obtain ⟨rfl,rfl⟩ := r.same y s
      exact ⟨rfl,rfl⟩

theorem Capture.same (y : UniqueEntries U) {E' : Engine V K}
    (p : Capture o' B A U E c) (q : Capture o' B A U E' b) : E = E' ∧ c = b := by
  cases p with
  | compile w =>
    cases q with
    | compile u =>
      obtain ⟨rfl,rfl⟩ := w.static y u
      exact ⟨rfl,rfl⟩

theorem Capture.unique (p : Capture o' B A U E c) : Unique E := by
  cases p with
  | compile w =>
    cases w with
    | store =>
      rintro _ _ _ _ _ ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl⟩
      exact ⟨rfl,rfl⟩

end Fetch

end
end FastLDMI.TS2
