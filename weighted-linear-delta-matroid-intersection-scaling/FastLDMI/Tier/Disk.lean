import FastLDMI.Tier.Branch
import FastLDMI.Frontier.Sparse

/-!
# Directory of the currently sealed boundary

An occupied entry stores one earlier snapshot and the two matrices of
its packet. Entries do not point to future versions. At a regular
ancestor the same physical head may be used again, so a lookup checks
the owners of all axes of a component before opening an entry.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V} {a : W → U}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

variable {p : V → ℤ} {v : V → K} {δ : ℤ} {N : Polar.Change V K} {t : Twig V K}

open Polar.Frontier

structure Disk (V K : Type) where
  initial : V
  first : V → ℤ
  length : ℤ
  row : V → K
  low : Store V K
  base : V → ℤ
  linear : Matrix V V K
  skew : Matrix V V K
  history : Finset V

inductive Bin (V K : Type)
  | empty
  | record (mark : V → Option V) (entry : V → Option (Disk V K)) (below : V → Bin V K)

namespace Bin

def owner : Bin V K → V → Option V
  | .empty => fun _ => none
  | .record m _ _ => m

def read : Bin V K → V → Option (Disk V K)
  | .empty => fun _ => none
  | .record _ s _ => s

def under : Bin V K → V → Bin V K
  | .empty => fun _ => .empty
  | .record _ _ t => t

end Bin

def Disk.pack (d : Disk V K) (e : U → V) (j k : U) : Packet U K :=
  ⟨j,k,d.linear.submatrix e e,d.skew.submatrix e e⟩


variable {P₀ : Book V K} {d : Disk V K} {Y : Bin V K} {j₀ : U}

structure Holds (P P₀ : Book V K) (C : V → Prop) (h : V) (d : Disk V K)
    (A : Polar.Change V K) (M : Polar.Change V K) (f : V → K) : Prop where
  start : C d.initial
  mate : ∀ i, C i → P.mate i = P₀.mate i
  payment : ∀ i, C i → P.pay i = P₀.pay i
  hidden : ∀ i, C i → ¬P.visible i
  sparse : ∀ i, C i → i ∉ d.history → ∀ j, C j → d.linear i j = (1 : Matrix V V K) i j
  valid : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → ∀ j k, e j = d.initial → e k = h → (d.pack e j k).Valid (d.low.q ∘ e)
  effect : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → ∀ j k, e j = d.initial → e k = h →
      P.tile e d.base M =
        ((d.pack e j k).apply (P₀.tile e d.low.q A)).act (basis (fan k (f ∘ e)))

structure Sealed (P P₀ : Book V K) (Y : Bin V K) (C : V → Prop) (h : V) (q : V → ℤ)
    (M : Polar.Change V K) (l : ℤ) (f : V → K) (d : Disk V K)
    (A N : Polar.Change V K) : Prop extends Stem P C h q M l f d.base where
  old : Branch P₀ C d.initial d.first A d.length d.row d.low.toBed N
  held : Holds P P₀ C h d A M f
  room : ∀ i, C i → h ≠ i → f i ≠ 0 → d.base h + 2 ≤ d.base i
  owner : ∀ i, C i → Y.owner i = some h
  entry : Y.read h = some d

namespace Holds
omit [Fintype V]
variable (y : Holds P P₀ C h d A M f)
include y

theorem retouch (n : Retag C h v N M) (a : v h = 1) :
    Holds P P₀ C h d A N (combine h f v) := by
  refine ⟨y.start,y.mate,y.payment,y.hidden,y.sparse,y.valid,?_⟩
  intro U _ _ e s j k b u
  rw [← P.act e d.base M (n s k u),y.effect s j k b u,combine_view s u]
  simp only [Table.act,← Matrix.mul_assoc,basis_mul,
    fan_compose (show (v ∘ e) k = 1 by rw [Function.comp_apply,u,a])]

theorem congr (n : Agrees C q r M N) : Holds P P₀ C h d A N f := by
  refine ⟨y.start,y.mate,y.payment,y.hidden,y.sparse,y.valid,?_⟩
  intro U _ _ e s j k b u
  rw [← y.effect s j k b u,Book.tile,Book.tile,block_eq s n.2]

theorem sum (s : Span C e) (m : e j₀ = d.initial) (a : e k = h) :
    ∑ i, P.offset (e i) = (∑ i, P₀.offset (e i)) + (d.pack e j₀ k).offset (d.low.q ∘ e) := by
  have z := congrArg (fun T => Table.fee T ∅) (y.effect s j₀ k m a)
  simp only [Table.act,Packet.apply,Book.tile,cost,sum_empty] at z
  omega

theorem base (s : Span C e) (m : e j₀ = d.initial) (a : e k = h) :
    d.base ∘ e = (d.pack e j₀ k).target (d.low.q ∘ e) :=
  congrArg Table.q (y.effect s j₀ k m a)

end Holds

namespace Sealed
omit [Fintype V]
variable (z : Sealed P P₀ Y C h q M l f d A N)
include z

theorem face : Cluster P C h q M := by
  apply z.toStem.face
  · intro i w
    rw [z.held.mate _ w]; exact z.old.low.mate w
  intro U _ _ e s k b
  apply Covers.free (z.top s k b) (coord_plane _) (vertical_ray ..)
  exact fun _ _ i _ => z.held.hidden (e i) (s.mem _)

theorem retouch {O : Polar.Change V K} (n : Retag C h v O M) (a : v h = 1)
    (c : ∀ i, C i → v i ≠ 0 → q h ≤ q i) (r' : Shift C h q r δ) (u : 0 < l+δ) :
    Sealed P P₀ Y C h r O (l+δ) (combine h f v) d A N :=
  by
    refine ⟨z.toStem.retouch n a c r' u,z.old,z.held.retouch n a,?_,z.owner,z.entry⟩
    intro i p t b
    by_cases y : f i = 0
    · have k : v i ≠ 0 := fun w => b (by simp [combine,y,w,t])
      have w := c i p k
      rw [z.prices _ z.center,z.prices _ p,if_pos rfl,if_neg (Ne.symm t)] at w
      have := z.positive
      omega
    exact z.room i p t y

theorem length (r' : Shift C h q r δ) (u : 0 < l+δ) :
    Sealed P P₀ Y C h r M (l+δ) f d A N := by
  have a := z.retouch Retag.refl (by simp) (fun i _ v => by
    by_cases p : h = i
    · rw [p]
    exact (v (by simp [p])).elim) r' u
  simpa [combine] using a

theorem congr {O : Polar.Change V K} (a : Agrees C q r M O) :
    Sealed P P₀ Y C h r O l f d A N :=
  ⟨z.toStem.congr a,z.old,z.held.congr a,z.room,z.owner,z.entry⟩

end Sealed

end
end FastLDMI.Tier
