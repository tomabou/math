import NR15.Root.HighMenu

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]

variable {t : Stage F} {x : Digit.Frame F} {G : Parts t x} {f : Fin (width t x) → ℕ}
    {s : Search.Labels} {K : Grid F} {p : Mouth.Scale}
local notation "S" => Snapshot.live (t.read x)
local notation "D" => Snapshot.dual (t.read x)
local notation "B" => Snapshot.chosen (t.read x)
local notation "W" => markedCost t.charge (Snapshot.marks (t.read x))
local notation "A" => t.array.matrix

def offer (t : Stage F) (x : Digit.Frame F) (k : Fin (width t x)) := bids t x k.val

def granted (t : Stage F) (x : Digit.Frame F) (s : Search.Labels)
    (p : Mouth.Scale) (k : Fin (width t x)) := accept t x s p k.val = true

variable (a : Consent.Sites t x G f)
include a

theorem query :
    (quick t x = true ↔ Root.Sites.common (G.nodes S) (S).card) ∧
      ∀ k : Fin (width t x), (vote t x).2 k.val = true ↔
        k ∈ Root.Sites.picked G S (fun _ => 0) 0 :=
  Rule.correct a.forest (Consent.masks (t:=t) (s:=x)) (fun _ => rfl) 0

theorem ordinary (u : quick t x = true) :
    offer t x = Root.Sites.width G S (fun _ => 0) 0 (fun _ => 1) := by
  funext k
  rw [offer,bids,ite_eq_left u,Rule.amounts,tab_in _ _ k.isLt,Root.Sites.width]
  have h : (vote t x).1 = true := u
  simp only [(query a).2,h,ite_true]

theorem scarce (u : quick t x ≠ true) : (G.nodes S).special (S).card :=
  Sparse.old a.forest.reduced (mt (query a).1.mpr u)

theorem special (u : quick t x ≠ true) :
    offer t x = G.width S f ∧ ∀ i, offer t x i ≤ duration t x := by
  have z := Branched.measured (M:=duration t x) a.forest Consent.masks a.depot a.valid a.limits
  have e : offer t x = G.width S (fun i => min (duration t x) (f i)) := by
    unfold offer bids;rw [ite_eq_right u];exact z
  refine ⟨?_,?_⟩
  · rw [e]
    obtain ⟨_,k,⟨_,w⟩,d⟩ := bounded a.forest Consent.masks a.depot a.valid a.limits
    erw [ite_eq_left (scarce a u)] at w
    have q : f k ≤ duration t x := by
      rw [duration,ite_eq_right u,←d];exact a.eligible.upper
    funext i;unfold Locations.width
    split
    · exact min_eq_right ((w _ (by assumption)).trans q)
    rfl
  rw [e]
  intro i;unfold Locations.width
  split;exact min_le_left _ _;exact Nat.zero_le _

theorem before :
    G.Legal D (offer t x) ∧ ∀ i, offer t x i ≤ duration t x := by
  by_cases h : quick t x = true
  · rw [ordinary a h]
    refine ⟨(Root.Sites.safe a.forest.fits a.working.ready.valid (fun i _ =>
      Locations.first_room a.forest.fits a.working.ready.coherent
        a.working.ready.valid a.working.ready.exhausted i)).1,?_⟩
    intro i;rw [duration,ite_eq_left h,Root.Sites.width];split <;> omega
  refine ⟨?_,(special a h).2⟩
  rw [(special a h).1]
  exact (a.choices.apply a.forest.fits a.working.ready.valid (fun _ _ => le_rfl)).1

theorem positive : 0 < duration t x := by
  by_cases h : quick t x = true
  · simp [duration,h]
  rw [duration,ite_eq_right h]
  exact lt_of_lt_of_le (bounded a.forest Consent.masks a.depot a.valid a.limits).1.pos a.eligible.upper

end Glide
end NR15.Root.High
