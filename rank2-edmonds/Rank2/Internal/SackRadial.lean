import Rank2.Internal.Reclass

/-! Live checks imply the complete family of border minor identities,
including all pairs with one or both endpoints dormant. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent)
open Pulse (Rigid)
open Bag (Live Graph Side Cluster Rep Partition induce tie heads)
open Set
variable {m n r : ℕ} {K : Type} [Field K]
    {W Z : Cells m K} {f g h : Fin m → Fin m} {σ : Fin r → Fin m} {τ : Fin n → Fin m}
    {x y z u v k l : Fin m} {a b c i j : Fin n}
    {E E' : Fin m → Fin m → Prop}

variable {p : Fin m → Fin m}

def Radial (W : Cells m K) (f : Fin m → Fin m) :=
  ∀ ⦃x y u v⦄, f x = f y → f u ≠ f x → f v ≠ f x →
    H W u x * H W v y = H W u y * H W v x

theorem Pairs.weak (hr : Pairs W f p) (q : Partition (Edge W) f)
    (g : Graph (Edge W)) (hp : Pivots W f p) (he : f u ≠ f v) :
    H W u v = H W u (f v) * H W (p (f v)) v * (H W (p (f v)) (f v))⁻¹ := by
  by_cases hu : Live (Edge W) f u
  · by_cases hv : Live (Edge W) f v
    · have h := (Cut.fits_cells.mp (hr he hu hv)).1
      rw [H,h]; rfl
    have h₁ : H W u v = 0 := by_contra fun e => hv ⟨u,he,g.symm e⟩
    have h₂ : H W (p (f v)) v = 0 := by
      by_contra e
      exact hv ⟨_,by rw [(hp _).1]; exact g.ne (hp.edge q _),g.symm e⟩
    rw [h₁,h₂,mul_zero,zero_mul]
  have h₁ : H W u v = 0 := by_contra fun e => hu ⟨v,he.symm,e⟩
  have h₂ : H W u (f v) = 0 := by_contra fun e => hu ⟨_,by rw [q.stable]; exact he.symm,e⟩
  rw [h₁,h₂,zero_mul,zero_mul]

theorem Pairs.radial (hr : Pairs W f p) (q : Partition (Edge W) f)
    (g : Graph (Edge W)) (hp : Pivots W f p) : Radial W f := by
  intro x y u v e hu hv
  rw [hr.weak q g hp hu,hr.weak q g hp hv,hr.weak q g hp (hu.trans_eq e),
    hr.weak q g hp (hv.trans_eq e),e]
  ring

theorem Radial.side (hr : Radial W f) (g : Graph (Edge W)) (x : Fin m) :
    Side (Edge W) (tie f x) := by
  intro i hi j hj e u hu v hv
  have he : f i = f u := hi.trans hu.symm
  have ht := hr he (show f j ≠ f i from fun h => hj (h.trans hi))
    (show f v ≠ f i from fun h => hv (h.trans hi))
  rw [g.swap u v,g.swap u j,g.swap i v]
  apply Iff.trans (show Edge W v u ↔ H W j i * H W v u ≠ 0 from
    (mul_ne_zero_iff_left (g.symm e)).symm)
  rw [ht,mul_ne_zero_iff]
  rfl

theorem Radial.orig (hr : Radial W g) (q : Graph (Edge W))
    (h : Centers (Edge W) g τ) : Partition (Edge W) g := by
  refine ⟨h.stable,hr.side q,?_⟩
  intro i
  obtain ⟨j,e,g⟩ := h.exit i
  rw [h.stable] at e
  exact ⟨j,e,g⟩

theorem contracted (q : Partition E f) (g : Graph E) (t : Rep E f τ) :
    Graph (induce E τ) := by
  refine ⟨fun _ _ => g.swap _ _,fun _ => g.irref _,?_⟩
  intro U hu hv
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  obtain ⟨x,hx,y,hy,e⟩ := g.meet (t.at ⁻¹' U)
    ⟨τ i,by rw [mem_preimage,t.index]; exact hi⟩
    ⟨τ j,by rw [mem_compl_iff,mem_preimage,t.index]; exact hj⟩
  have hn : t.at x ≠ t.at y := fun g => hy (show t.at y ∈ U from g ▸ (show t.at x ∈ U from hx))
  exact ⟨t.at x,hx,t.at y,hy,((t.edges q g hn).mp e).2.2⟩

end Rank2.Internal.Sack
