import NR15.Root.HighLinks

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glow
open NR53.Phys NR53.Skew NR53.Front NR53.Wedge
variable {F U H : Type} [Field F] [DecidableEq F] {n p r e v : ℕ} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {d : Gap (Fin n)}
  {z : Depot F} {s : Search.Labels} {a : Mem ℕ}
  {L : Prices r e} {A : Mat F r p} {w : Fin p → ℤ} {B : Selection p} {S : Selection r}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {G : Locations r e v} {u : Fin v → ℕ}
  {live : Mem Bool} {strength names : Mem ℕ}

def site (G : Locations r e v) (S : Selection r) (x : ↥S) := G.site x.val
def grant (u : Fin v → ℕ) (k : Fin v) := 2*u k
def tip (m : Fin n → Fin n) (g : ↥S → Fin n) (x : ↥S) := m (g x)
def offers (z : Depot F) (r : ℕ) (live : Mem Bool) (strength : Mem ℕ) :=
  Ordinary.adds z.1.1.1.1.1 r live z.1.2 strength
def which (z : Depot F) (r : ℕ) (live : Mem Bool) (names : Mem ℕ)
    (s : Search.Labels) (i : ℕ) := offers z r live names (s i).2
def tag (v : ℕ) [NeZero v] (name : Mem ℕ) (i : Fin n) :=
  if h : name i.val < v then (⟨_,h⟩ : Fin v) else 0

variable [NeZero v]
theorem signal (c : Chart A w B S L z R P f m g)
    (l : ∀ i : Fin r, live i.val = true ↔ i ∈ S)
    (power : ∀ i ∈ S, strength i.val = grant u (G.site i))
    (index : ∀ i ∈ S, names i.val = (G.site i).val)
    (tr : Lines.Traced d R (evalAt n z.1.1.2) (offers z r live strength) s) :
    Signal d (tip m g) (site G S) (grant u) (Lines.score s)
      (tag v (which z r live names s)) := by
  have eq (x : ↥S) : offers z r live strength (tip m g x).val = grant u (site G S x) :=
    (c.extra l x).trans (power _ x.property)
  constructor
  · intro x;rw [←eq];exact tr.seed _
  intro i a
  obtain ⟨j,h,t⟩ := tr.point i a
  obtain ⟨x,rfl⟩ : ∃ x, tip m g x = j := by
    by_contra! e
    have z₀ : offers z r live strength j.val = 0 := c.unchanged l j e
    have := d.nn j i
    omega
  rw [eq] at t
  have q : which z r live names s i.val = (site G S x).val := by
    rw [which,h]
    exact (c.extra l x).trans (index _ x.property)
  exact ⟨x,by simp [tag,q],t⟩

end Glow
end NR15.Root.High
