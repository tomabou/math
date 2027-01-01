import FastLDMI.Tier.WeakPrice.Fee

/-! # A parity and budget invariant on an evolving partition -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}


def Budget (L : Polar.Change V K) (J : Finset V) (q : V → ℤ) (w : ℤ) :=
  ∀ D, Shows (L * graph J 0) D → cost q D ≤ w

structure Live (g : V → V) (L : Polar.Change V K) (J : Finset V)
    (q : V → ℤ) (w : ℤ) : Prop where
  iso : Iso L
  groups : Grouped g L
  even : ∀ c, Closed g c → Polar.Even (part (lift c) L * graph (within c J) 0)
  budget : Budget L J q w

theorem bound : Budget L J q w ↔ Under (L * graph J 0) q (2*w - ∑ i, q i) := by
  simp only [Budget,Under,score_eq]
  exact forall_congr' fun _ => forall_congr' fun _ => by omega

theorem Budget.push (v : Budget L J q w) (u : Iso L) (z : Preserves q q M) :
    Budget (M*L) J q w := by
  rw [bound,Matrix.mul_assoc]
  exact (bound.mp v).map (u.map (coord_plane _)) z

theorem Budget.empty (v : Budget L J q w) (a : Shows (L * graph J 0) ∅) : 0 ≤ w := by
  simpa [cost] using v _ a

namespace Live
variable (v : Live g L J q w)
include v

theorem merge (e : Merges g k) : Live k L J q w :=
  ⟨v.iso,v.groups.coarser e,fun c z => v.even c fun _ _ p => z (e p),v.budget⟩

theorem push (a : Preserves q q M)
    (b : Preserves (fun _ => 1) (fun _ => 1) M)
    (f : Grouped g M) : Live g (M*L) J q w := by
  refine ⟨a.toIso.mul v.iso,f.mul v.groups,?_,v.budget.push v.iso a⟩
  intro c d
  have h := v.groups.split d
  have t := f.split d
  rw [part_mul t h,Matrix.mul_assoc]
  exact (t.preserves b (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).even
    ((h.iso v.iso).map (coord_plane _)) (v.even _ d)

theorem raised (a : Closed g c) (h : V) (b : 0 ≤ l) :
    Live g L J (Sectional.raised c h l q) w := by
  refine ⟨v.iso,v.groups,v.even,fun D z => ?_⟩
  have t := grow_le q h b (v.even _ a _ ((chart_partition (v.groups.split a)).mp z).1)
  have u := v.budget _ z
  rw [Sectional.raised,extend_cost]
  omega

theorem link (a : Alt X) (f : Aligned g X) (p : Respects (-q) q X) :
    Live g (slide X * L) J q w :=
  v.push (slide_preserves a p) (slide_count a) f.slide

theorem change (u : IsUnit A.det) (f : Aligned g A) (p : Respects q q A) :
    Live g (Polar.basis A * L) J q w :=
  v.push ((⟨u,p,rfl⟩ : Polar.Compatible q q A).preserves) (basis_count u) f.basis

end Live

end
end FastLDMI.Tier.WeakPrice
