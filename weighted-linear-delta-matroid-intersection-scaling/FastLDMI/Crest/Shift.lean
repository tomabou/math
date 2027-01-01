import FastLDMI.Crest.Merge

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Crest
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {R : Matrix W V K}
variable [DecidableEq K]
local notation "wing" => (Stash.base C x d h)
local notation "mid" => (Grove.layer C P.mate x d 1)
local notation "next₀" => (Grove.next C P.mate x d 1)
local notation "out" => (Grove.clean C P.mate x d 1)
local notation "root₀" => (peak wing h out)
local notation "prev₀" => (peak wing h x)


theorem back (d : Decision V K) (R : Matrix W V K) (j : W) (i : V) :
    (R*d.back) j i = R j i - d.rate i * R j (d.group i) := by
  rw [Decision.back,Matrix.mul_sub,Matrix.mul_one,sub_apply,Matrix.mul_apply]
  simp [Decision.mix,mul_comm]

theorem back_fixed (w : d.group i = i) (R : Matrix W V K) (j : W) :
    (R*d.back) j i = R j i := by
  rw [back]; simp [Decision.rate,w]

theorem back_hub (w : d.group i = h) (t : h ≠ i) (R : Matrix W V K) (j : W) :
    (R*d.back) j i = R j i - d.row i * R j h := by
  rw [back,Decision.rate,w,if_neg t]

def total (C : Finset V) (μ : V → V) (x : Store V K) (d : Decision V K) :=
  d.back * (undo (Grove.layer C μ x d 1)).back *
    (Prune.shear univ (Grove.next C μ x d 1)).back

variable (z₀ : Scene P C x L) (w₀ : Hunt.Action x.m x.B x.q α f C d)
  (k₀ : Huge M a C x d h)
include z₀ w₀ k₀

theorem rise (s : 2 ≤ M) (q : C ⊆ E) (e : E.card = a)
    (j₀ : Affords M a D C wing x out t) (y₀ : Forest P (inside C) out N)
    (n₀ : Tier.Normal (Fintype.card V+1) .empty (inside C) out) :
    Tower.Rise M a D C E x out root₀ (priorEvent C h x d) t := by
  obtain ⟨p,y,_,u⟩ := affect z₀ w₀ k₀ s
  have c := (card_le_card q).trans e.le
  have a₀ := p.sub.trans q
  refine ⟨p,a₀,by rw [y]; exact k₀.big,by rw [y]; exact k₀.half,
    (card_le_card a₀).trans e.le,?_,c,u,by rw [y];exact j₀,
    fun _ w => p.reach y₀ n₀ (Nat.lt_succ_self _) a₀ w⟩
  intro i g j l v
  rw [y] at g ⊢
  exact mem_part.mpr ⟨l,(Armed.coarser (z₀.change w₀) v).trans (mem_part.mp g).2⟩

theorem undo_quiet (b : i ∈ wing) (R : Matrix W V K) (j : W) :
    (R*(undo mid).back) j i = R j i := by
  rw [back]
  simp [Decision.rate,undo,shut z₀ w₀ k₀ b]

theorem remove (b : i ∈ wing) :
    (Prune.shear univ next₀).group i = h :=
  (label z₀ w₀ k₀ _).mpr (mem_part.mp b).2

theorem center (R : Matrix W V K) (j : W) :
    (R * total C P.mate x d) j h = R j h := by
  have g := in_group z₀ w₀ k₀
  rw [total,← Matrix.mul_assoc,← Matrix.mul_assoc,back_fixed (remove z₀ w₀ k₀ g),
    undo_quiet z₀ w₀ k₀ g,back_fixed (head z₀ w₀ k₀ g)]

theorem side (b : i ∈ wing) (t : h ≠ i) (R : Matrix W V K) (j : W) :
    (R * total C P.mate x d) j i =
      R j i - (d.row i + (Prune.shear univ next₀).row i) * R j h := by
  have g := in_group z₀ w₀ k₀
  rw [total,← Matrix.mul_assoc,← Matrix.mul_assoc,back_hub (remove z₀ w₀ k₀ b) t,
    undo_quiet z₀ w₀ k₀ b,undo_quiet z₀ w₀ k₀ g,back_hub (head z₀ w₀ k₀ b) t,
    back_fixed (head z₀ w₀ k₀ g)]
  ring


end
end FastLDMI.Crest
