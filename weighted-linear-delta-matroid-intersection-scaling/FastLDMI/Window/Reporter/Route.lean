import FastLDMI.Window.Reporter.Bearing

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Reporter
open Patch Foil DTree
open MM (Result)
open Star Scan Polar.Bundle Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {C J' : Finset V}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}
  {z₁ : Trace (H V)} {a₀ : Clerk (H V) K} {r : H V → ℕ} {α : H V} {H₀ : Index (H V)}
variable {u₀ : Axis (H V)} {a : Indexing V} {hi lo : List (H V)}

theorem Schedule.awake (p : Schedule z order a) (e : h ∈ Motor.opened z) :
    ∃ k hi lo y f, a h = some (k,hi,lo) ∧ Open z order h k y f hi lo := by
  have r := p h
  cases w : a h with
  | none =>
    rw [w] at r
    cases r with
    | quiet q => exact (q e).elim
  | some v =>
    obtain ⟨k,hi,lo⟩ := v
    rw [w] at r
    cases r with
    | active q => exact ⟨k,hi,lo,_,_,rfl,q⟩

theorem Schedule.asleep (p : Schedule z order a) (e : h ∉ Motor.opened z) : a h = none := by
  have r := p h
  generalize w : a h = c at r ⊢
  cases r with
  | quiet => rfl
  | active q => exact (e q.activated).elim

theorem Schedule.file (p : Schedule z order a) (x : Arrival z t) (α : H V)
    (d : (display z t).hub α = α) : Filing z t α (pages a α) := by
  cases α with
  | inr i => exact .same trivial
  | inl h =>
    have v : z.m h = h := by
      by_cases u : h ∈ t
      · exact x.base.alone.fix _ u
      simpa [display,problem,Motion.head,u] using d
    by_cases e : h ∈ Motor.opened z
    · obtain ⟨k,hi,lo,y,f,b,r⟩ := p.awake e
      rw [pages,b];exact r.file x
    rw [pages,p.asleep e]
    apply Filing.same
    cases w : Arbor.below z h with
    | none => exact w
    | some g => exact (e (Motor.mem_opened.mpr ⟨v,g.1,g.2,w⟩)).elim

variable [DecidableEq K]

theorem Schedule.bearing (p : Schedule z order a) (x : Arrival z t) (e : a₀.value = drift z)
    (z₁ : Trace (H V)) (a' : (display (release z) t).hub α = α)
    (b : keep z.m a α = true) : Bearing z t order a₀ z₁ α := by
  by_cases c : sealedHere z ((display z t).hub α)
  · exact quiet order x e z₁ a' c
  cases j : (display z t).hub α with
  | inr i => rw [j] at c; exact (c trivial).elim
  | inl h =>
    have q : (display z t).hub (inl h) = inl h := by rw [← j,x.before.fix]
    have m : z.m h = h := by
      by_cases d : h ∈ t
      · exact x.base.alone.fix _ d
      simpa [display,problem,Motion.head,d] using q
    have w : h ∈ Motor.opened z := by
      rw [j] at c
      cases u : Arbor.below z h with
      | none => exact (c u).elim
      | some o => exact Motor.mem_opened.mpr ⟨m,_,_,u⟩
    obtain ⟨k,hi,lo,y,f,r,v⟩ := p.awake w
    obtain ⟨i,u,rfl⟩ := (x.hub_left m v.packet).mp j
    have l : i = k := by simpa [keep,u,r] using b
    subst i
    rw [Bearing,j]
    exact ⟨v.suffix x,fun g => v.anchor x e g⟩

theorem Schedule.compass (p : Schedule z order a) (x : Arrival z t) (e : a₀.value = drift z)
    (s : order.Perm v.indices) (z₁ : Trace (H V)) :
    Compass a₀ z₁ (display z t) (display (release z) t) (rank order) (keep z.m a) :=
  ⟨distinct s,fun _ g h => (p.bearing x e z₁ g h).1,fun _ g h => (p.bearing x e z₁ g h).2⟩

end Reporter

end
end FastLDMI.Gliding
