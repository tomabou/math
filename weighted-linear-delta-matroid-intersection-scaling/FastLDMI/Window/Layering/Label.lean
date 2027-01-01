import FastLDMI.Window.Canopy.Reshape

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform Foil Spool Stride
noncomputable section
namespace Layering
open Canopy MM
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J D E : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {c : V → Twig V K} {p : Twig V K}
  {d₀ d₁ : Board V K} {order order' refs roots : List V}
/-- Entry test for this layer. It uses only the owner array and the
current partition, without chasing any link to a sealed component. -/
def Ample (Y : Tier.Bin V K) (R : V → Prop) (x : Store V K) (h : V) :=
  x.m h = h ∧ R h ∧ ¬ Guarded Y (clan x.m h) h (x.nodes h)

def misses (owner : V → Option V) (m : V → V) :=
  univ.filter fun i => owner i ≠ some (m i)

def outsiders (v : Axis V) (owner : V → Option V) (m : V → V) :=
  Session.Add.choose (fun i => ⟨decide (owner i ≠ some (m i)),
    steps [.read,.read,.read,.read,.read,.read,.jump,.jump,.write]⟩) v.indices

theorem outsiders_ok (v : Axis V) (owner : V → Option V) (m : V → V) :
    (outsiders v owner m).value = (Crown.kept v (misses owner m)).value ∧
    (outsiders v owner m).cost ≤ 3+18*v.len := by
  have e : (fun i => decide (owner i ≠ some (m i))) =
      fun i => decide (i ∈ misses owner m) := by ext; simp [misses]
  obtain ⟨u,p⟩ := Session.Add.chosen (fun i => ⟨decide (owner i ≠ some (m i)),
    steps [.read,.read,.read,.read,.read,.read,.jump,.jump,.write]⟩) v.indices
    (n:=9) (fun _ => le_rfl)
  obtain ⟨w,-⟩ := Session.Add.chosen (fun i => ⟨decide (i ∈ misses owner m),
    steps [.read,.read,.read]⟩) v.indices (n:=3) (fun _ => le_rfl)
  refine ⟨?_,p⟩
  simp only [outsiders,Crown.kept,u,w,e]

theorem missed (v : Axis V) (m : V → V) (Y : Tier.Bin V K) (p : m h = h) :
    0 < (Crown.count v m (outsiders v Y.owner m).value).value h ↔
      ¬ Tier.Pinned Y (clan m h) h := by
  have a := Crown.count_ok v m (misses Y.owner m) h
  rw [p] at a
  rw [(outsiders_ok v _ _).1,a,card_pos]
  constructor
  · rintro ⟨i,q⟩ pin
    obtain ⟨b,r⟩ := Crown.mem.mp q
    apply (mem_filter.mp b).2
    rw [r,p]
    exact pin _ r
  intro z
  unfold Tier.Pinned at z
  push Not at z
  obtain ⟨i,s,t⟩ := z
  exact ⟨i,Crown.mem.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [show m i = h from s.trans p];exact t⟩,s⟩⟩

end Layering

end
end FastLDMI.Gliding
