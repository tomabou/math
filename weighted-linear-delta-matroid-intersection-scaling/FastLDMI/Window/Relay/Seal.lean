import FastLDMI.Window.Relay.Register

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

def makeTrace (v : Index V) (d : Desk V K) (r : V → V) (g : V → ℕ) (m : ℕ)
    (J : Dates V) (e : Bank V K) :=
  let a := contest v d r g m J e
  let tag := fun i => d.tag r i
  -- Two tabulations. A key and a parent are written for every index.
  (⟨⟨J.stamp,fun i => a.value (tag i),tag⟩,
    a.cost+22*v.len+steps [.read,.read,.jump,.read,.read,.read,.read,.read,.read,
      .jump,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.write,.write]⟩ :
    Result (Trace V))

def namedTrace (s : State V K) (g : V → ℕ) (m : ℕ) (v : V → Option V) :=
  (⟨fun i => schedule s g m (some i),fun i => v (s.tag i),s.tag⟩ : Trace V)

theorem Right.makeTrace_ok (u : Right s g m J) (v : Index V) (a : e.Serves E κ)
    (b : Function.Injective g) (t : d.Plays D s R p) (z : s.Closed M) :
    let k := makeTrace v d D.hub g m J e
    (∃ h, Election s E (schedule s g m) (dilate m) g h ∧ k.value = namedTrace s g m h) ∧
    k.cost ≤ 29+(130+(65+κ)*(added s).card)*Fintype.card V := by
  obtain ⟨x,y⟩ := u.elect_ok v t z a b
  have k : d.tag D.hub = s.tag := funext t.owner
  have l : J.stamp = fun i => schedule s g m (some i) := funext fun i => congrFun u.rank (some i)
  refine ⟨⟨_,x,?_⟩,?_⟩
  · simp only [makeTrace,k,l,namedTrace]
  simp only [makeTrace,steps,List.length_nil,List.length_cons,v.length]
  rw [add_mul 108] at y
  rw [add_mul 130]
  omega

structure Results (D E : Data V K) (s : State V K) (g : V → ℕ) (m : ℕ)
    (w : V → Record V) (z : Trace V) (u : V → Record V) : Prop where
  named : ∃ h, Election s E (schedule s g m) (dilate m) g h ∧ z = namedTrace s g m h
  pin : ∀ h, Saved D E s g m w h (u h)

def certify (v : Index V) (X : Sheet V K) (r : V → V) (g : V → ℕ) (m : ℕ)
    (e : Bank V K) :=
  let a := catalog v X.desk r g m
  let b := makeTrace v X.desk r g m a.value e
  let c := register v X.desk r g m a.value e X.entries
  (⟨(b.value,c.value),a.cost+b.cost+c.cost+steps [
    .read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.write]⟩ : Result (Trace V × (V → Record V)))

end Relay

end
end FastLDMI.Gliding
