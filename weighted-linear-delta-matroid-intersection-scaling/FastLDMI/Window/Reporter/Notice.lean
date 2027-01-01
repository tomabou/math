import FastLDMI.Window.Reporter.Lists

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
abbrev Leaf (V : Type) := Option (V × List (H V) × List (H V))

structure Open (z : Store V K) (order : List V) (h k : V)
  (y : Store V K) (f : V → K) (hi lo : List (H V)) : Prop where
  root : z.m h = h
  packet : Arbor.below z h = some (y,f)
  major : Crown.Major (family z.m h) (scatter z) (family (scatter z) k)
  rear : suffix order.idxOf (family z.m h) (family (scatter z) k)
  priority : Priority order.idxOf (family (scatter z) k) h (exactRow y.q h f)
  lists : Lists (family z.m h) (family (scatter z) k) hi lo

inductive Notice (z : Store V K) (order : List V) (h : V) : Leaf V → Prop
  | quiet (a : h ∉ Motor.opened z) : Notice z order h none
  | active {k y f hi lo} (w : Open z order h k y f hi lo) :
      Notice z order h (some (k,hi,lo))

abbrev Indexing (V : Type) := V → Leaf V

def Schedule (z : Store V K) (order : List V) (g : Indexing V) :=
  ∀ h, Notice z order h (g h)

theorem ranked (a : Arrival z t) (w : Coverage Y z order d X) (e : z.m h = h)
    (q : Arbor.below z h = some (y,f)) (s : order.Perm v.indices) :
    ∃ E, Crown.Major (family z.m h) (scatter z) E ∧ suffix order.idxOf (family z.m h) E ∧
      Priority order.idxOf E h (exactRow y.q h f) := by
  have t := (w q).rank
  have c : Canopy.cut z.m h = family z.m h := by ext i;rw [Canopy.mem_cut,family_mem,e]
  rw [c,e] at t
  obtain ⟨J,b,l,r⟩ := t.endpoints (fun i _ => s.mem_iff.mpr (v.contains i)) (family_mem.mpr e)
  refine ⟨J,b.relabel ?_,l,?_⟩
  · intro i p j u
    rw [Tier.Pending.scatter_on q ((family_mem.mp p).trans e.symm),
      Tier.Pending.scatter_on q ((family_mem.mp u).trans e.symm)]
  intro i p n
  unfold exactRow at n
  split at n
  · exact r _ p n (by symm;assumption)
  contradiction

theorem chosen (a : Arrival z t) (w : Coverage Y z order d X) (e : z.m h = h)
    (q : Arbor.below z h = some (y,f)) (s : order.Perm v.indices) :
    let i := (maximum z.m (rank order) h v.indices).value
    let E := family (scatter z) (scatter z i)
    Crown.Major (family z.m h) (scatter z) E ∧ suffix order.idxOf (family z.m h) E ∧
      Priority order.idxOf E h (exactRow y.q h f) := by
  obtain ⟨J,r,l,u⟩ := ranked a w e q s
  obtain ⟨g,b⟩ := picked v e r l
  let i := (maximum z.m (rank order) h v.indices).value
  have t : family (scatter z) (scatter z i) = J := by
    rw [← b]
    ext j
    rw [family_mem,Crown.mem]
    exact ⟨fun x => ⟨family_mem.mpr (by
      rw [← a.scatter_same j,x,a.scatter_same i];exact family_mem.mp (r.subset g)),x⟩,And.right⟩
  clear b;subst J;exact ⟨r,l,u⟩

end Reporter

end
end FastLDMI.Gliding
