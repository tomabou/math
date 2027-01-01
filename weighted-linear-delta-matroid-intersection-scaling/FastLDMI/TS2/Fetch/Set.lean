import FastLDMI.TS2.Fetch.Recover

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

def Fast (E : Engine V K) :=
  ∀ i q t, E.fetch i q t → t ≤ 8 ∧ q.length ≤ E.width + 1

def Solid (U : List (Entry V K)) := ∀ u ∈ U, Fast u.api ∧ Unique u.api

theorem light (h : Solid U) (p : Collect w k U q b) : b ≤ 64*width U+3 := by
  induction p with
  | nil => simp [steps,width]
  | @skip k t q u U _ _ ih =>
    have e := ih (fun _ n => h _ (.tail _ n))
    have r := costFind_bound w k u.api.width
    rw [width]
    omega
  | @take k t q u U i a b _ v _ ih =>
    have e := ih (fun _ n => h _ (.tail _ n))
    have r := costFind_bound w k u.api.width
    obtain ⟨f,g⟩ := (h u (.head _)).1 _ _ _ v
    rw [width,emitCost_eq]
    simp only [steps,List.length_cons,List.length_nil]
    omega

inductive Gather (U : List (Entry V K)) :
    List (Key n) → List (List V) → ℕ → Prop
  | nil : Gather U [] [] (steps [.read,.jump,.write])
  | cons {i a d q b D c} :
      Collect (insert i a) 0 U q b →
      Gather U d D c →
      Gather U ((i,a)::d) (q::D)
        (steps [
      .read,.jump,.read,.read,.read,.read,.read,.write,.jump,.read,
      .jump,.read,.write,.write,.write] + b + c)

namespace Gather

theorem unique (h : Solid U) (p : Gather U d D c) (r : Gather U d F b) :
    D = F ∧ c = b := by
  induction p generalizing F b with
  | nil => cases r;exact ⟨rfl,rfl⟩
  | cons z _ ih =>
    cases r with
    | cons x y =>
      obtain ⟨rfl,rfl⟩ := z.same x (fun _ n => (h _ n).2)
      obtain ⟨rfl,rfl⟩ := ih y
      exact ⟨rfl,rfl⟩

theorem length (p : Gather U d D c) : D.length = d.length := by induction p <;> simp_all

theorem time (h : Solid U) (p : Gather U d D c) : c ≤ 64*(width U+1)*d.length+3 := by
  induction p with
  | nil => simp [steps]
  | cons z _ ih =>
    have e := light h z
    simp only [List.length_cons,steps,List.length_nil]
    nlinarith

theorem entry (p : Gather U d D c) {i : ℕ} (a : i < d.length) (b : i < D.length) :
    ∃ k, Collect (insert (d.get ⟨i,a⟩).1 (d.get ⟨i,a⟩).2) 0 U (D.get ⟨i,b⟩) k := by
  induction p generalizing i with
  | nil => exact (Nat.not_lt_zero _ a).elim
  | cons w r ih =>
    cases i with
    | zero => exact ⟨_,w⟩
    | succ i => simpa using ih (i:=i) (by simpa using a) (by simpa using b)

end Gather

end Fetch

end
end FastLDMI.TS2
