import FastLDMI.Meter.Work

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Meter
open Arbor Polar Motion Isle Stability
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

variable {n k : ℕ}
def group (C : Finset V) (m : V → V) (h : V) := C.filter fun j => m j = h

def prune (n : ℕ) (C : Finset V) : Twig V K → Twig V K
  | .point => .point
  | .pair R J => .pair R J
  | .fork l f b a => if n < C.card then
      .fork l f b (fun i => prune n (group C b.m i) (a i)) else .point

def top (n : ℕ) (C : Finset V) (x : Store V K) : Store V K :=
  ⟨x.toBed,fun i => prune n (group C x.m i) (x.nodes i)⟩

def single (h : V) (t : Twig V K) : Store V K :=
  ⟨⟨fun _ => h,fun _ => 0,0⟩,fun _ => t⟩

theorem single_joint (h : V) (t : Twig V K) (i j : V) :
    joint (single h t) i j = depth i j t := if_pos rfl

theorem rank_group (x : Store V K) (a : i ∈ C) (k : ℕ) (p : 0 < k) :
    rank (group C x.m (x.m i)) (single (x.m i) (x.nodes (x.m i))) i k = rank C x i k := by
  refine rank_scope p (filter_subset ..) ?_ ?_
  · intro j b
    rw [single_joint,joint,if_pos (mem_filter.mp b).2.symm]
  intro j b g
  exact if_neg fun t => g (mem_filter.mpr ⟨b,Eq.symm t⟩)

theorem rank_extend (a : 0 < k) (s : k ≤ C.card) (t : 0 ≤ u)
    (z : Lift C x y u) (v : i ∈ C) :
    rank C y i k = rank C x i k + u := by
  rcases t.eq_or_lt with rfl|p
  · rw [add_zero]
    apply rank_scope a (Subset.rfl)
    · intro j b; simp [z _ v _ b]
    · exact fun _ m n => (n m).elim
  exact rank_lift a s p z v

theorem lift_fork (C : Finset V) (h : V) (l : ℤ) (f : V → K) (b : Bed V K)
    (a : V → Twig V K) :
    Lift C (Store.mk b a) (single h (.fork l f b a)) (max 0 l) := by
  intro i _ j _
  rw [single_joint,depth,add_comm]
  rfl


end
end FastLDMI.Meter
