import FastLDMI.Window.Relay.Pass

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} {a b : Option (H V)}
variable [DecidableEq K] {κ : ℕ} {C : Clerk (H V) K}
  {X : Sheet (H V) K} {p : Keys (H V)} {W U₁ : H V → Record (H V)}
open DTree Arms.Dag MM Blocking.Emit
variable {e : Bank (H V) K} {d₀ : Desk (H V) K}

namespace Relay

def coefficient (d : Desk (H V) K) (e : Bank (H V) K) (i : V) :=
  if d.mode e.hub (inl i) = .full then
    let r := d.measure e (inl i)
    (⟨r.value,r.cost+steps [.read,.read,.write,.read,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.write]⟩ : Result K)
  else ⟨0,steps [.read,.read,.write,.read,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.write]⟩

def choose (v : Index V) (t : Finset V) (d : Desk (H V) K) (e : Bank (H V) K) :=
  let a := v.fill 0 (coefficient d e)
  -- The group and mode fields are filled by separate scalar passes.
  let group := fun i => Motion.erase (d.tag e.hub (inl i))
  let mode := fun i => if i ∈ t then Kind.pin else d.mode e.hub (inl i)
  (⟨⟨group,mode,a.value⟩,a.cost+38*v.len+steps [.read,.read,.read,.read,.jump,.read,
    .read,.read,.read,.read,.read,.read,.jump,.read,.read,.write,.write,.write]⟩ :
    Result (Decision V K))

theorem coefficient_ok (a : e.Serves (display x t) κ)
    (b : d₀.Plays (display x t) s univ p) (i : V) :
    (coefficient d₀ e i).value = s.label (display x t) (inl i) ∧
      (coefficient d₀ e i).cost ≤ 100+4*κ := by
  simp only [coefficient,a.hub,b.mode,State.label,steps,List.length_nil,List.length_cons]
  split
  · have h : s.active (inl i) := by rw [State.active]; simp [*]
    obtain ⟨y,k⟩ := b.measure a h
    exact ⟨y,by dsimp only; omega⟩
  exact ⟨rfl,by dsimp only; omega⟩

theorem choose_ok (v : Index V) (a : e.Serves (display x t) κ)
    (b : d₀.Plays (display x t) s univ p) :
    (choose v t d₀ e).value = plan x.m (tight x.q x.B) t s ∧
      (choose v t d₀ e).cost ≤ 26+(145+4*κ)*Fintype.card V := by
  obtain ⟨l,y⟩ := v.fill_spec 0 _ _ (fun i => (coefficient_ok a b i).1)
    (fun i => (coefficient_ok a b i).2)
  rw [v.length,← add_assoc,add_mul] at y
  simp only [choose,a.hub,b.owner,b.mode,l,steps,List.length_nil,List.length_cons,v.length]
  exact ⟨rfl,by rw [add_mul 145]; omega⟩

end Relay

end
end FastLDMI.Gliding
