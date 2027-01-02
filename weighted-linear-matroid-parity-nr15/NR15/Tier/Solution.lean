import NR15.Tier.Contact
import NR15.Tier.ResultCost
import NR15.Tier.Spread

/-! Semantic form of the actual local O3 output. The only data read
here are the input arrays, the greedy list, and the O3 result. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Set
variable {F W U : Type} [Field F] [DecidableEq F]
  [Fintype W] [DecidableEq W]
  {x : Input F} {a : Mem ℕ} {n : ℕ} {L : Mem Ids}
  {leg : Y x → B x ⊕ W} {z : B x ⊕ W → ℕ}
  {K : Matrix (B x) W F} {f : B x ⊕ W → F} {key : Labels x → ℤ}

structure Solution (K : Matrix (B x) W F) (f : B x ⊕ W → F) (leg : Y x → B x ⊕ W)
    (z : B x ⊕ W → ℕ) (a : Mem ℕ) (n : ℕ) (L : Mem Ids) : Prop where
  honest : Tiers F (wanted K f leg) (score x) (atLabel x a n L)
  scale : ∀ i : Fin n, ∃ c : F, c ≠ 0 ∧
    (fun k => evaluated x n L a i.val (placeNo z k)) = c • wanted K f leg (labels x n L i)
  sparse : let p := palette x a n L
           Trim.Shape n (evaluated x n L a) p.2.1 p.2.2 (placeNo z) p.1

variable [Fintype U] [DecidableEq U]
  {A : Matrix (Positions x) (Positions x) F}
  {E : (U → F) →ₗ[F] (Option (Positions x) → F)}
  {R : (Option (Positions x) → F) →ₗ[F] (U → F)}
  {u : Labels x → U → F} {b : U → ℤ} {mark : P x → Bool}

theorem Dictionary.solution (q : Dictionary x A E R u b mark)
    (p : Represents x K f leg (locY x)) (t : Numbers x leg z a) (s : Stars x leg)
    (pos : 0 < black x) (price : Exterior.Price key)
    (ord : ∀ y r, key y < key r → charge x mark y ≤ charge x mark r)
    (all : range (Builder.labels x n L) = greedy F (equalPart b (charge x mark) u) key) :
    Solution K f leg z a n L := by
  have h (i) : Builder.labels x n L i ∈ greedy F (family K f leg) key := by
    rw [← q.labels p price.strict ord,← all]
    exact mem_range_self _
  exact ⟨q.realizations p t s pos price ord all,
    evaluated_realized p t h (pos.trans_le (Nat.le_add_right ..)),shaped p t s h pos⟩

end NR15.Tier.Builder

namespace NR15.Tier.Tree
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
open Builder Finset Matrix Module
variable {F I H W : Type} [Field F] [DecidableEq F] [DecidableEq I]
  [Fintype W] [DecidableEq W]
  {x : Builder.Input F}
  {o : Fin (count x) → H} {leg : Y x → B x ⊕ W}
  {K : Matrix (B x) W F} {f : B x ⊕ W → F}
  {A : Form F (I → F)} {d : Dual F (I → F)}
  {stem : H → I} {v : Fin (count x) → I → F}
  {w : B x ⊕ W → I → F} {z : B x ⊕ W → ℕ}
  {a : Mem ℕ} {n : ℕ} {L : Mem Ids}
  {r : Fin (count x) → ℤ}

def directions (w : B x ⊕ W → I → F) (z : B x ⊕ W → ℕ)
    (i : Realized x a n L) : I → F :=
  extend (F := F) w (fun k => evaluated x n L a i.val.val (placeNo z k))

namespace Coordinates
variable (c : Coordinates A d o stem v leg w K f) (s : Solution K f leg z a n L)
  (price : ∀ i, scores x i.val = r i)
include c s

def selectedAt (i : Realized x a n L) : Choice o := c.decode (chooseTicket s.honest i)

theorem selectedAt_eq (i : Realized x a n L) :
    (c.selectedAt s i).val = picks (atLabel x a n L i) := rfl

include price in
theorem priority (i : Realized x a n L) :
    priorities x n L i.val.val = amount r (c.selectedAt s i) := by
  rw [priorities_eq,score_eq,c.weights price]
  rfl

theorem expanded (mono : Ordinary.MonoTrial (white x) f) (i : Realized x a n L) :
    ∃ t : F, t ≠ 0 ∧ directions w z i =
      t • responseOn A d (letter o stem v) (c.selectedAt s i) := by
  obtain ⟨b,m,e⟩ := s.scale i.val
  obtain ⟨u,h,q⟩ := lifted_answer (K := K) mono (chooseTicket s.honest i)
  have h' : lifted leg (chooseTicket s.honest i) = labels x n L i.val :=
    ticket_legal (actual s.honest i)
  rw [h'] at q
  exact ⟨b*u,mul_ne_zero m h,by
    rw [directions,e,q,map_smul,map_smul,c.reading,mul_smul]
    rfl⟩

end Coordinates
end NR15.Tier.Tree
