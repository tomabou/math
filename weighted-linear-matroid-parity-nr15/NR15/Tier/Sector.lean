import NR53.TrailRoot

/-! Slicing a terminal certificate along the ownership partition.
A slice keeps ordinary vertices and the two ends of each local wire.
The metric witness is pulled back, so no collapse of full distances
is needed on white vertices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Sector
open NR53 NR53.Phys NR53.Skew Classical Matrix

variable {F I E V J H : Type} [Field F] [Fintype V] [Fintype E] [Fintype H] [Fintype J]
variable (Z : FieldBook F I E V) (f : J ↪ I) (d : H ↪ E)

def send : Terminal J H ↪ V :=
  (f.sumMap (d.prodMap (.refl Bool))).trans Z.names.toEmbedding

def cut : Cuts H (Terminal J H) where
  part h := (send Z f d) ⁻¹' Z.cuts.part (d h)
  len h := Z.cuts.len (d h)

def book : FieldBook F J H (Terminal J H) where
  names := Equiv.refl _
  side := Z.side ∘ (send Z f d)
  fee := Z.fee ∘ (send Z f d)
  cuts := cut Z f d
  mat := Z.mat.submatrix (send Z f d) (send Z f d)

def trail (D : Trail V) := D.pull (some ∘ send Z f d)

@[simp] theorem first (i : J) :
    send Z f d ((book Z f d).names.first i) = Z.names.first (f i) := rfl

@[simp] theorem extra (h : H) (b : Bool) :
    send Z f d ((book Z f d).names.extra h b) = Z.names.extra (d h) b := rfl

def Closed := ∀ e, e ∉ Set.range d → ∀ u, send Z f d u ∉ Z.cuts.part e

variable {Z f d}
variable (c : Closed Z f d)

include c in
theorem depth (x : Terminal J H) :
    (cut Z f d).depth x = Z.cuts.depth (send Z f d x) := by
  apply Fintype.sum_of_injective d d.injective
  · intro i h
    exact ite_eq_right (c i h x)
  · intro i
    rfl

include c in
theorem dist (x y : Terminal J H) :
    (cut Z f d).dist x y = Z.cuts.dist (send Z f d x) (send Z f d y) := by
  apply Fintype.sum_of_injective d d.injective
  · intro i h
    exact ite_eq_left (by simp only [c i h x,c i h y])
  · intro i
    rfl

theorem alt {W : Type} [Fintype W] {A : Matrix V V F} (a : Alt A) (l : W → V) :
    Alt (A.submatrix l l) := by
  intro x
  have h := a (embed l x)
  rw [dotProduct_comm,dot_embed,dotProduct_comm] at h
  have e : (A *ᵥ embed l x) ∘ l = A.submatrix l l *ᵥ x :=
    funext fun i => dot_embed l (A (l i)) x
  rw [e] at h
  exact h

theorem fixed {x : Terminal J H} (h : (book Z f d).fixedSite x) :
    Z.fixedSite (send Z f d x) := by
  rcases h with h|⟨e,b,rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨d e,b,rfl⟩

include c in
theorem projected {D : Trail V} {s : I → ℤ} {r : I → I}
    (v : Z.Projected D s r) {t : J → ℤ} {a : J → J}
    (price : ∀ i, s (f i) = t i) (same : ∀ i j, a i = a j → r (f i) = r (f j)) :
    (book Z f d).Projected (trail Z f d D) t a := by
  refine ⟨fun i => (v.realSide (f i)).trans (price i),
    fun i j e h => v.together (f i) (f j) (same i j e) (d h),
    fun i j e => v.paired _ _ (same i j e),
    fun i => v.signs (d i),fun i => v.across (d i),fun i => v.raised (d i),
    fun i j => (v.split (d i) (d j)).trans d.injective.ne_iff,
    ?_,alt v.alt _,fun _ _ h => v.legal _ _ h,
    fun x h => (depth c x).trans (v.depth _ (fixed h)),
    fun x y h k => (dist c x y).trans (v.dist _ _ (fixed h) (fixed k))⟩
  intro i j
  rcases v.nested (d i) (d j) with h|h|h
  · exact .inl (Set.preimage_mono h)
  · exact .inr (.inl (Set.preimage_mono h))
  exact .inr (.inr (Set.disjoint_left.mpr fun _ a b => Set.disjoint_left.mp h a b))

end NR15.Tier.Sector
