import FastLDMI.Window.Relay.One

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Relay
variable {b : V → Bool} {v : Index V} {r₀ : Option V → ℕ}
variable {J : Dates V} {e₁ : Bank V K}

def winner (d : Desk V K) (r : V → V) (g : V → ℕ) (m : ℕ) (J : Dates V)
    (e : Bank V K) (i : V) :=
  let k := test g J e (dilate m (d.born r i)) i
  let a := preferred g (dilate m ∘ d.rank) J.rank (some (i,d.first r i)) k.value
  (⟨(a.map Prod.snd).getD none,k.cost+steps [
    .read,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.read,.jump,.read,
    .read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.write,.add,.mul,.add,
    .read,.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,
    .jump,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.read,.read,
    .read,.jump,.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.jump,
    .read,.read,.read,.read,.add,.mul,.add,.jump,.read,.read,.read,.read,.jump,.read,
    .read,.read,.write,.read,.jump,.read,.write,.write]⟩ : Result (Option V))

def contest (v : Index V) (d : Desk V K) (r : V → V) (g : V → ℕ) (m : ℕ)
    (J : Dates V) (e : Bank V K) := v.fill none (winner d r g m J e)

theorem Right.elect_ok (u : Right s g m J) (v : Index V) (t : d.Plays D s R p)
    (w : s.Closed M) (a : e.Serves E κ) (b : Function.Injective g) :
    let x := contest v d D.hub g m J e
    Election s E (schedule s g m) (dilate m) g x.value ∧
      x.cost ≤ 8+(108+(65+κ)*(added s).card)*Fintype.card V := by
  have f (i : V) : (winner d D.hub g m J e i).cost ≤ 101+(65+κ)*(added s).card := by
    have k := (u.test_ok i (dilate m (d.born D.hub i)) a b).2
    simp only [winner,steps,List.length_cons,List.length_nil]
    omega
  obtain ⟨r,h⟩ := v.fill_spec none _ _ (fun _ => rfl) f
  rw [v.length,← add_assoc] at h
  refine ⟨?_,h⟩
  intro i act
  have z := State.has_tag (w.valid.shape.fix i)
  have e₀ : s.active (s.tag i) := by rwa [State.active,z.1]
  let y := test g J e (dilate m (s.born i)) (s.tag i)
  have l := (u.test_ok (s.tag i) (dilate m (s.born i)) a b).1
  rw [u.rank] at l
  change Best _ _ _ y.value at l
  obtain ⟨j,x⟩ := elect (i := i) l
  refine ⟨_,l,?_⟩
  have k : d.rank = s.rank := funext t.rank
  simp only [contest,r,winner,t.born e₀,z.2.2,t.first e₀,z.2.1,k,u.rank]
  change _ = some (_,((preferred _ _ _ _ y.value).map Prod.snd).getD none)
  rw [x]
  rfl

end Relay

end
end FastLDMI.Gliding
