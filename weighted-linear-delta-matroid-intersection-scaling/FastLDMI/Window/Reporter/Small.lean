import FastLDMI.Window.Reporter.Route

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

def small (z : Store V K) (a : Indexing V) (h : V) :=
  match a h with
  | none => ∅
  | some (k,_) => family z.m h \ family (scatter z) k

def burden (z : Store V K) (a : Indexing V) :=
  ∑ h ∈ Motor.opened z, (small z a h).card

variable (p : Schedule z order a)
include p

theorem Schedule.shade (h : V) :
    Crown.light (family z.m h) (scatter z) + (small z a h).card ≤
      (family z.m h).card * Nat.log 2 (family z.m h).card := by
  by_cases g : h ∈ Motor.opened z
  · obtain ⟨k,hi,lo,y,f,e,m⟩ := p.awake g
    rw [small,e];exact m.major.light
  simp [small,p.asleep g,Crown.light_bound]

theorem Schedule.burden (r : Gain.Splits E z.m (scatter z) (Motor.opened z)) :
    Reporter.burden z a ≤ Gain.lightBill E z.m (scatter z) := by
  have x := r.toRegion.light_gain (fun h => (small z a h).card) (fun h _ => p.shade h)
  have y : Reporter.burden z a ≤ ∑ h ∈ Gain.roots E z.m, (small z a h).card :=
    sum_le_sum_of_subset r.roots
  dsimp only at x
  unfold Gain.lightBill
  omega

theorem Schedule.side (h : V) :
    Clerk.side (pages a (inl h)) = (small z a h).card := by
  by_cases g : h ∈ Motor.opened z
  · obtain ⟨k,hi,lo,y,f,e,m⟩ := p.awake g
    rw [small,pages,e];exact m.lists.light
  simp [small,pages,p.asleep g,Clerk.side]

theorem Schedule.light (x : Arrival z t) :
    (Bound.light (display (release z) t) (keep z.m a)).card ≤ Reporter.burden z a := by
  let r := fun h => left (small z a h)
  have v : Bound.light (display (release z) t) (keep z.m a) ⊆
      (Motor.opened z).biUnion r := by
    rintro (i|i) q
    · have u := (mem_filter.mp q).2
      by_cases e : i ∈ t
      · simp [display,problem,Motion.head,e,keep] at u
      change keep z.m a (Motion.head (scatter z) t (inl i)) = false at u
      rw [Motion.head,if_neg e,keep,x.scatter_same] at u
      have w : z.m i ∈ Motor.opened z := by
        by_contra n
        rw [p.asleep n] at u
        contradiction
      obtain ⟨k,hi,lo,y,f,b,m⟩ := p.awake w
      refine mem_biUnion.mpr ⟨z.m i,w,on_left.mpr ?_⟩
      simp only [small,b,mem_sdiff,family_mem,true_and]
      simpa [b] using u
    simp [Bound.light,display,problem,Motion.head,keep] at q
  apply le_trans (card_le_card v) (le_trans card_biUnion_le _)
  simp [r,left,Reporter.burden]

end Reporter

end
end FastLDMI.Gliding
