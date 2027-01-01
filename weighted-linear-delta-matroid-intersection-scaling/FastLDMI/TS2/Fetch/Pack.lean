import FastLDMI.TS2.Fetch.Path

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

abbrev Key (n : ℕ) := Fin n × Finset (Fin n)
variable {P : Script (Fin n) K} {i : Fin n} {v : Fin n × Fin n}
    {l : List (Dag.Label (Fin n) K)} {d : List (Key n)}

def Pile (M : Fin n → Symbol (Fin n) K) (u : List (Mark (Fin n) K))
    (a : Finset (Fin n)) := ∀ t c, ∃ b, Replay M u t c (t ∪ a) b

theorem start (M : Fin n → Symbol (Fin n) K) : Pile M [] ∅ :=
  fun t _ => ⟨_,by rw [union_empty];exact .nil⟩

theorem Pile.add (p : Pile M u a) (i : Fin n) : Pile M (.add i :: u) (insert i a) := by
  intro t c
  obtain ⟨b,z⟩ := p (insert i t) (c+1)
  rw [union_insert,← insert_union]
  exact ⟨b,.add z⟩

theorem Pile.lift (p : Pile M u a) (e : Climb (view M 0) s (x.atRow 0) w) :
    Pile M (.climb s x :: u) (a ∪ w) := by
  intro t c
  obtain ⟨b,z⟩ := p (t ∪ w) (c+w.card)
  rw [union_comm a,← union_assoc]
  exact ⟨b,.climb e z⟩

def Correct (M : Fin n → Symbol (Fin n) K) (v : Dag.Label (Fin n) K) (k : Key n) : Prop :=
  k.1 = v.1.2 ∧ ∃ b, Replay M v.2.stack ∅ 0 k.2 b

def copied (n : ℕ) := steps [
      .read,.jump,.read,.read,.write] + n * steps [
      .read,.jump,.jump,.read,.read,.read,.write,.write,.add,.jump]

def emit (M : Fin n → Symbol (Fin n) K) (v : Fin n × Fin n) :
    Script (Fin n) K → Finset (Fin n) → List (Key n) → Measured (List (Key n))
  | .empty,_,d => ⟨d,steps [.read,.jump,.read]⟩
  | .say _,a,d => ⟨(v.2,a) :: d,steps [
      .read,.jump,.read,.read,.read,.read,.write,.write,.write,.write,
      .write]⟩
  | .fork p q,a,d =>
    let r := emit M v q a d
    let l := emit M v p a r.result
    ⟨l.result,steps [
      .read,.jump,.read,.read,.read,.jump,.read,.jump,.read] + r.time + l.time⟩
  | .add i p,a,d =>
    let r := emit M v p (insert i a) d
    ⟨r.result,steps [
      .read,.jump,.read,.read,.read,.write,.read,.write,.jump,.read] + copied n + r.time⟩
  | .lift s x p,a,d =>
    let y := climb M s n le_rfl x a
    let r := emit M v p y.result d
    ⟨r.result,steps [
      .read,.jump,.read,.read,.read,.read,.jump,.read,.jump,.read] + copied n + y.time + r.time⟩

theorem emit_valid (o : Ordered (view M 0)) (p : Pile M u a)
    (f : List.Forall₂ (Correct M) l d) :
    List.Forall₂ (Correct M) (P.deck u v ++ l) (emit M v P a d).result := by
  induction P generalizing a u d l with
  | empty => exact f
  | say =>
    obtain ⟨b,g⟩ := p ∅ 0
    rw [empty_union] at g
    exact .cons ⟨rfl,b,g⟩ f
  | fork _ _ ih r =>
    rw [Script.deck,List.append_assoc]
    exact ih p (r p f)
  | add i _ ih => exact ih (p.add i) f
  | lift s x _ ih =>
    obtain ⟨w,b,e⟩ := climb_valid (s:=s) (x:=x) (a:=a) o le_rfl (fun j _ _ => j.isLt)
    simpa only [emit,e,Script.deck] using ih (p.lift b) f

end Fetch

end
end FastLDMI.TS2
