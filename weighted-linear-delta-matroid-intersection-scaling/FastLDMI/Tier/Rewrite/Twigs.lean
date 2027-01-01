import FastLDMI.Tier.Rewrite.Directory

/-! # Sharing the pair arrays and installing the selected endpoints -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {h i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse
variable {d : Axis V} {z : Traverse.State V K} {θ : V → V}
  {H₀ : Matrix V V K} {O : Polar.Change V K}
  {G : Batch.Deck V K}

variable {D₀ : Finset V} {B₀ : Matrix V V K}
  {policy : Policy} {n₀ n₁ : ℕ} {R : Matrix V V K}


def updatedRows (m : V → V) (D : Finset V) (z : Traverse.State V K) : Matrix V V K :=
  Matrix.of fun i j => match z.nodes (z.m i) with
  | .pair R _ => Selected.revised m D (z.m i) R i j
  | _ => 0

def replacement (R B : Matrix V V K) (w : V → Twig V K) (i : V) : Twig V K → Twig V K
  | .point => .point
  | .pair .. => .pair R B
  | .fork .. => w i

def leaves (m : V → V) (D : Finset V) (z : Traverse.State V K)
    (B : Matrix V V K) (w : V → Twig V K) (i : V) :=
  replacement (updatedRows m D z) B w i (z.nodes (z.m i))

def Hidden (S : Selection V K) (z : Traverse.State V K) :=
  ∀ i, folded (z.nodes (z.m i)) → ¬S.book.visible i

theorem rows (t : z.nodes h = .pair R J) (c : z.m i = h)
    (m : V → V) (D : Finset V) (j : V) :
    updatedRows m D z i j = Selected.revised m D h R i j := by
  rw [updatedRows,of_apply,c,t]

variable [DecidableEq K]

theorem twigs (d : Axis V)
    (g : Boundary S (z.part h) P z.q p M N (Route.leaf (z.nodes h)) B D)
    (a : Choice z D θ) (s : z.m h = h) (p₀ : S.pick = physical z D)
    (n : S.terminal = z.q) (y : Hidden S z) (b : Alt B)
    (e : Stored P z.bank (z.part h) h z.q M (z.nodes h)) :
    Back S (z.part h) P z.q (bin d z θ B) (θ h) p N
      (leaves S.book.mate D z B (held d z θ B) (θ h)) := by
  have aa (l : ¬folded (z.nodes h)) (i : V) (u : z.part h i) :
      i ∈ S.pick ↔ i ∈ D := by
    rw [p₀,mem_physical,show z.m i = h from u]
    exact and_iff_left l
  have hh (l : folded (z.nodes h)) (i : V) (u : z.part h i) :
      ¬S.book.visible i := y i (by rwa [show z.m i = h from u])
  rw [leaves,a.within _ s]
  generalize t : z.nodes h = node at g e ⊢
  cases e with
  | point u w =>
    have l : ¬folded (z.nodes h) := by simp [t,folded]
    rw [a.keep _ s l]
    exact point g (aa l) (fun _ _ => congrFun n _) (free d z θ B l u.openAt) u w
  | pair u w =>
    have l : ¬folded (z.nodes h) := by simp [t,folded]
    rw [a.keep _ s l]
    exact Selected.replace ⟨g,u,w,aa l,a.leaf h _ _ s t⟩
      (fun _ _ c _ => rows t c _ _ _) (free d z θ B l u.openAt) b
  | fork u w =>
    have l : folded (z.nodes h) := by simp [t,folded]
    exact hold d g a s p₀ (hh l) t (by rw [t]; exact .fork u w)
  | held u w =>
    have l : folded (z.nodes h) := by simp [t,folded]
    exact hold d g a s p₀ (hh l) t (by rw [t]; exact .held u w)

end
end FastLDMI.Tier.Rewrite
