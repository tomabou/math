import FastLDMI.Window.Reporter.Identity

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

variable [DecidableEq K]

theorem Open.anchor (p : Open z order h k y f hi lo) (x : Arrival z t)
    (e : a₀.value = drift z) (g : z₁.on (inl h)) :
    Priority (rank order) (family (display (release z) t).hub (inl k)) (inl h)
      ((a₀.plan z₁ (display z t)).read (inl h)) := by
  intro j v n
  obtain ⟨i,u,rfl⟩ := member.mp ((p.identify x).mp (family_mem.mp v))
  have q := family_mem.mp (p.major.subset u)
  change z₁.read (display z t) a₀.value (inl h) (inl i) ≠ 0 at n
  rw [e,x.reads p.root p.packet q g] at n
  obtain ⟨b,r⟩ := p.priority _ u n
  exact ⟨family_mem.mpr ((p.identify x).mpr (on_left.mpr b)),r⟩

def Bearing (z : Store V K) (t : Finset V) (order : List V) (a₀ : Clerk (H V) K)
    (z₁ : Trace (H V)) (j : H V) :=
  suffix (rank order) (family (display z t).hub ((display z t).hub j))
    (family (display (release z) t).hub j) ∧
  (z₁.on ((display z t).hub j) →
    Priority (rank order) (family (display (release z) t).hub j) ((display z t).hub j)
      ((a₀.plan z₁ (display z t)).read ((display z t).hub j)))

theorem quiet (order : List V) (x : Arrival z t) (e : a₀.value = drift z)
    (z₁ : Trace (H V)) (a : (display (release z) t).hub α = α)
    (p : sealedHere z ((display z t).hub α)) : Bearing z t order a₀ z₁ α := by
  have q (i : H V) (h : (display z t).hub i = (display z t).hub α) :
      (display (release z) t).hub i = α ∧ drift z i = 0 := by
    obtain ⟨w,b⟩ := x.sealed_eq (h.symm ▸ p : sealedHere z ((display z t).hub i))
    exact ⟨w.trans (h.trans ((x.sealed_eq p).1.symm.trans a)),b⟩
  have b (i : H V) (h : i ∈ family (display (release z) t).hub α) :
      (display z t).hub i = (display z t).hub α := by
    rw [← x.outward i,family_mem.mp h]
  refine ⟨⟨fun _ h => family_mem.mpr (b _ h),fun i _ j h _ =>
    family_mem.mpr (q _ (family_mem.mp h)).1⟩,?_⟩
  intro u i h n
  have l := (q _ (b i h)).2
  have v : (display z t).hub α = i := by
    by_contra m
    exact n (by simp [Clerk.plan,Trace.roster,Trace.read,e,m,l])
  rw [v]
  exact ⟨h,le_rfl⟩

end Reporter

end
end FastLDMI.Gliding
