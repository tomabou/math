import FastLDMI.Window.Reporter.Inform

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

def pages (a : Indexing V) : H V → Sheets (H V)
  | inl i => (a i).map Prod.snd
  | inr _ => none

def keep (m : V → V) (a : Indexing V) : H V → Bool
  | inl i => match a (m i) with
    | none => true
    | some (k,_) => decide (i = k)
  | inr _ => true

theorem relate (a : Arrival z t) (m : z.m h = h) (w : Arbor.below z h = some (y,f))
    {α : H V} :
    (display z t).hub α = inl h ↔ α ∈ left (family z.m h) := by
  rw [a.hub_left m w,member]
  simp [family_mem]

namespace Open
variable (p : Open z order h k y f hi lo)
include p

theorem activated : h ∈ Motor.opened z :=
  Motor.mem_opened.mpr ⟨p.root,_,_,p.packet⟩

theorem parent (x : Arrival z t) : z.m k = h := by
  obtain ⟨i,b,e⟩ := p.major.child
  have g : i ∈ family (scatter z) k := e ▸ Crown.nonempty b
  rw [← family_mem.mp g,x.scatter_same,family_mem.mp b]

theorem identify (x : Arrival z t) {α : H V} :
    (display (release z) t).hub α = inl k ↔ α ∈ left (family (scatter z) k) := by
  cases α with
  | inr i =>
    change inr i = inl k ↔ _
    simp
  | inl i =>
    by_cases e : i ∈ t
    · have v : scatter z i ≠ k := by
        intro b
        exact x.local_move p.root p.packet ((x.scatter_same i).symm.trans ((congrArg z.m b).trans (p.parent x))) e
      simp [display,problem,Motion.head,e,family_mem,v]
    simp [display,problem,Motion.head,e,family_mem,release]

theorem file (x : Arrival z t) : Filing z t (inl h) (some (hi,lo)) := by
  exact .burst p.root p.packet
    (fun i v => (p.identify x).mpr ((p.lists.major i).mp v))
    (fun i => (p.lists.all i).trans (relate x p.root p.packet).symm) p.lists.clear

theorem suffix (x : Arrival z t) :
    Gliding.suffix (rank order) (family (display z t).hub (inl h))
      (family (display (release z) t).hub (inl k)) := by
  have e : family (display z t).hub (inl h) = left (family z.m h) := by
    ext;rw [family_mem,relate x p.root p.packet]
  have b : family (display (release z) t).hub (inl k) = left (family (scatter z) k) := by
    ext;rw [family_mem,p.identify x]
  rw [e,b]
  refine ⟨map_subset_map.mpr p.rear.1,?_⟩
  intro i r j s w
  obtain ⟨i,u,rfl⟩ := member.mp r
  obtain ⟨j,v,rfl⟩ := member.mp s
  exact on_left.mpr (p.rear.2 _ u _ v w)

end Open

end Reporter

end
end FastLDMI.Gliding
