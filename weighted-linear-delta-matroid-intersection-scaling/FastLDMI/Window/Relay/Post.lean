import FastLDMI.Window.Relay.Group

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

def post (d : Desk V K) (r : V → V) (Q : Agenda V) (g : V → ℕ) (m : ℕ)
    (J : Dates V) (e : Bank V K) (w : V → Record V) (h : V) :=
  let k := dilate m (w h).cut
  let a := examine g J e h k (Q.family h)
  let b := preferred g (dilate m ∘ d.rank) J.rank (w h).hit a.value
  (⟨if r h = h ∧ d.mode r h = .pin then ⟨k,b⟩ else reset V,a.cost+steps [
    .read,.read,.read,.read,.read,.add,.mul,.add,.read,.read,.read,.read,.read,.read,
    .read,.read,.jump,.read,.read,.read,.jump,.read,.jump,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.jump,.read,.jump,.read,.read,.read,.read,.read,.jump,.read,
    .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,.read,.jump,.read,
    .read,.read,.read,.add,.mul,.add,.jump,.read,.read,.read,.read,.jump,.read,
    .read,.read,.write,.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.read,
    .read,.read,.read,.jump,.read,.jump,.read,.write,.write]⟩ : Result (Record V))

structure Saved (D E : Data V K) (s : State V K) (g : V → ℕ) (m : ℕ)
    (w : V → Record V) (h : V) (a : Record V) : Prop where
  cut : a.cut = if D.hub h = h ∧ s.mode h = .pin then dilate m (w h).cut else 0
  hit : D.hub h = h → s.mode h = .pin →
    ∃ u, Best g (schedule s g m)
        (Extras s (schedule s g m) a.cut (Trace.row E) ((family D.hub h).erase h)) u ∧
      a.hit = preferred g (dilate m ∘ s.rank) (schedule s g m) (w h).hit u

theorem Right.post_ok (u : Right s g m J) (h : V) (a : e.Serves E κ)
    (b : Function.Injective g) (t : d.Plays D s R p) (f : Q.Good D.hub ∅ ∅)
    (w : V → Record V) :
    let k := post d D.hub Q g m J e w h
    Saved D E s g m w h k.value ∧
    k.cost ≤ 100+(64+(65+κ)*(added s).card)*(family D.hub h).card := by
  obtain ⟨x,y⟩ := u.examine_ok h (dilate m (w h).cut) a b (Q.family h)
  rw [u.rank,f.cluster] at x
  rw [← List.toFinset_card_of_nodup (f.nodup h),f.cluster] at y
  have k : d.rank = s.rank := funext t.rank
  simp only [post,steps,List.length_nil,List.length_cons,k,u.rank,t.mode]
  refine ⟨⟨?_,?_⟩,by omega⟩
  · split <;> rfl
  intro h₀ j
  rw [if_pos ⟨h₀,j⟩]
  exact ⟨_,x,rfl⟩

end Relay

end
end FastLDMI.Gliding
