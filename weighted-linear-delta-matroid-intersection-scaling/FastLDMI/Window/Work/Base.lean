import FastLDMI.Window.Work.Desk

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

namespace Desk
variable {d : Desk V K} {g : V → Option (Option V)} {m : V → V}

def blank {A : Type} (v : Index V) (a : A) :=
  v.fill a fun _ => ⟨a,steps [.read,.write]⟩

omit [Fintype V] in
theorem blank_ok {A : Type} (v : Index V) (a : A) :
    (blank v a).value = (fun _ => a) ∧ (blank v a).cost ≤ 8+9*v.len :=
  v.fill_spec a _ _ (fun _ => rfl) (fun _ => le_rfl) (n := 2)

def start (v : Index V) (K : Type) [Field K] :=
  let r := v.add v
  let o := blank v (none : Option V)
  let k := blank v Kind.off
  let a := blank v (0:ℕ)
  let b := blank v (none : Option V)
  let f := blank v (0:K)
  let g := blank v (none : Option (Option V))
  let h := blank r.value ([] : List V)
  (⟨⟨o.value,k.value,a.value,b.value,f.value,g.value,1,⟨[],h.value⟩⟩,
    r.cost+o.cost+k.cost+a.cost+b.cost+f.cost+g.cost+h.cost + steps [
      .read,.read,.jump,.read,.write,.jump,.read,.write,.jump,.read,.write,.jump,
      .read,.write,.jump,.read,.write,.jump,.read,.write,.jump,.read,.write,.jump,
      .read,.write,.read,.write,.read,.write,.read,.write,.read,.write,.read,.write,
      .write,.write,.read,.write,.write]⟩ : Result (Desk V K))

theorem start_ok [DecidableEq K] (D : Data V K) (v : Index V) (p : Keys V) :
    (start v K).value.Plays D (initial D) ∅ p ∧ (start v K).cost ≤ 130*(v.len+1) := by
  have x := v.add_cost v
  have l : (v.add v).value.len = v.len+v.len := by rw [Index.length,Fintype.card_sum,v.length]
  obtain ⟨y,t⟩ := blank_ok (v.add v).value ([] : List V)
  rw [l] at t
  constructor
  · simp only [start,(blank_ok ..).1]
    refine ⟨fun _ => rfl,rfl,rfl,rfl,rfl,⟨by simp,?_⟩,rfl,?_⟩
    · exact fun _ e => (e rfl).elim
    exact ⟨by simp [Scan.initial],List.Pairwise.nil,fun _ => rfl⟩
  have a := (blank_ok v (none : Option V)).2
  have b := (blank_ok v Kind.off).2
  have c := (blank_ok v (0:ℕ)).2
  have f := (blank_ok v (0:K)).2
  have g := (blank_ok v (none : Option (Option V))).2
  simp only [start,steps,List.length_cons,List.length_nil]
  omega

end Desk

end
end FastLDMI.Gliding
