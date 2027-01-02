import NR15.Flag.WaveLoaded
import NR15.Flag.WaveFeed

/-! Demands at the destination timestamps. A rigid numerical
record may carry additional unused rows. These can be given the
terminal timestamp and are never selected by the interval scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {s : Fin N → ℤ} {m : ℕ}
open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {i j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)}



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom

open NR15.Tier.Fold
namespace Pass
variable {L ℓ t₀ j₀ k₀ : ℕ} {e : Fin L ≃ Fold.Bucket b₀ ℓ}
    {i₀ j₁ : Fin L}
    {ξ ξ' : Fold.Slot x → BasisAt F N} {γ γ' : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N} {P₀ : Bundle.Packet} {o₁ : Outlet F} {W : Mem Card}

variable {G G' : Archive F}
    (z₀ : Schedule b₀ M ℓ e)
    (run : Running b₀ M e y s n G ξ γ ψ t)
    (ext : Extends e t G ξ γ G' ξ' γ')


variable {u₁ : Bool}
open Bundle

variable {u₂ : Bool} {φ : ℕ → Dual F (Fin N → F)}
    {Y Y' : Mem F}

namespace Wave
variable {Q : Feed F} {Φ : Duo (Forms F N)} {V : Duo (Grid F)}
    {δ : ℝ} {j₂ j₃ : ℕ}


def Wants (B : Bank F) (Φ : Forms F N) (i j : ℕ) (φ : Dual F (Fin N → F)) :=
  j < B.1 ∧ due B j = i ∧ Φ j i = φ

structure Aligned (b₀ : Level.Sound N x) (M : Fold.Panel F)
    (e : Fin L ≃ Bucket b₀ ℓ) (n : ℕ) (Q : Feed F) : Prop where
  panel : Wave.panel Q = M
  level : Wave.level Q = ℓ
  width : Wave.width Q = N
  rank : Wave.rank Q = Level.count x
  start : Wave.start Q = n
  slot : ∀ i : Fin L, place Q i.val = (e i).val.val

structure Population (b₀ : Level.Sound N x) (M : Fold.Panel F)
    (e : Fin L ≃ Bucket b₀ ℓ) (n : ℕ) (Q : Feed F) (ψ : BasisAt F N)
    (Φ : Duo (Forms F N)) : Prop extends Aligned b₀ M e n Q where
  layout : ∀ i : Fin L, Pale.Layout b₀ (e i).val (schedule Q i.val).1
  trial : ∀ i : Fin L, Wants (bank Q false) Φ.1 i.val (trialId Q i.val)
    (trialProbe N (M,(e i).val.val))
  left : ∀ i : Fin L, ∀ j ∈ Light b₀ (e i).val, j.val < Level.count x →
    Wants (bank Q false) Φ.1 i.val j.val (pairProbe (M,(e i).val.val) (ψ j))
  right : ∀ i : Fin L, ∀ j ∈ Light b₀ (e i).val, Level.count x ≤ j.val →
    Wants (bank Q true) Φ.2 i.val j.val (pairProbe (M,(e i).val.val) (ψ j))
  pale : ∀ i : Fin L, ∀ j < pending Q i.val, Wants (bank Q true) Φ.2
    i.val (offset Q i.val+j) (Direct.erase (hub b₀ (e i).val)
    (paleAsk (M,(e i).val.val,(schedule Q i.val).1) N j))

def Live (e : Fin L ≃ Bucket b₀ ℓ) (n : ℕ)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N) (ψ : BasisAt F N)
    (Q : Feed F) (Φ : Duo (Forms F N)) (a b : ℕ) (V : Duo (Grid F)) :=
  ∀ u, Loaded e n ξ γ ψ u (bank Q u) (choice Φ u) a b (choice V u)

variable (p : Population b₀ M e n Q ψ Φ)
    (h₁ : Live e n ξ γ ψ Q Φ i₀.val (i₀.val+1) V)
include z₀ h₁

theorem asked {w : ℕ} {f : Dual F (Fin N → F)}
    (q : Wants (bank Q u₁) (choice Φ u₁) i₀.val w f) :
    Reads b₀ (e i₀).val (address N n i₀.val) ξ γ ψ u₁ f ((choice V u₁) w) := by
  have g : ranges (bank Q u₁) i₀.val (i₀.val+1) w := ⟨q.1,q.2.1.ge,q.2.1.trans_lt (by omega)⟩
  rw [← q.2.2]
  exact read_current z₀ (h₁ u₁ w g).2.2 rfl

include p
theorem offered :
    Offers b₀ M (e i₀).val (address N n i₀.val) ξ γ ψ (sample Q i₀.val V) := by
  refine ⟨⟨asked (u₁:=false) z₀ h₁ (p.trial i₀),fun _ v l =>
    asked (u₁:=false) z₀ h₁ (p.left _ _ v l),fun _ v l =>
    asked (u₁:=true) z₀ h₁ (p.right _ _ v l)⟩,p.layout i₀,?_⟩
  intro j m
  have y : (sample Q i₀.val V).2.2 j = V.2 (offset Q i₀.val+j) :=
    tab_in (fun _ => 0) (fun j => V.2 (offset Q i₀.val+j)) m
  rw [y]
  exact asked (u₁:=true) z₀ h₁ (p.pale i₀ j m)

end Wave
end Pass
end Bottom
end NR15.Flag.Ordered
