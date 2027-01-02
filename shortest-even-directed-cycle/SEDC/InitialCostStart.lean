import SEDC.InitialCost
import WeightedEdmonds.Tables.Implementation

/-!
# Deterministic initialization

Bounded-support probes let us fix one coordinate at a time. A final line
from the identity frame preserves the regularity conditions and supplies
invertibility. A reference center is used only to prove that this search
succeeds. The program never reads the reference.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Initial
open UCost UCost.Local WSlope WSlope.Global WSlope.Param
open WSlope.Param.Init (guarded segment segment_hit)
open UCost.Initial (Conditions points segmentCost pickGrid)

variable {Ω : Spec} {X ι : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {n L : X → ℕ} {s a : ℕ}
    {p : (x : X) → Block s (Labels (n x)) → (Labels (n x) → Ω.k (χ x)) → Prop}

theorem chooseFrame (h : Conditions E p)
    (hn : N E n) (hL : N E L)
    (hp : ∀ x, guarded a (p x)) (hg : ∀ x, a < L x)
    (hs : ∀ x, n x + Fintype.card (Block s (Labels (n x))) * a < L x)
    (hw : ∀ x i, ∃ v, p x i v) :
    ∃ v : (x : X) → Labels (n x) → Ω.k (χ x), RCost.Center E v ∧
      ∀ x, (Ymat (n x) (v x)).det ≠ 0 ∧ ∀ i, p x i (v x) := by
  have hl := Compute.labels hn
  obtain ⟨b,hb,hp'⟩ := h.greedy hl hl hL hp hg
    (fun x => (Nat.le_add_left _ _).trans_lt (hs x)) hw
  let v (x : X) (t : Ω.k (χ x)) := segment (base (n x) (Ω.k (χ x))) (b x) t
  let q (x : X) (t : Ω.k (χ x)) := (Ymat (n x) (v x t)).det ≠ 0 ∧ ∀ i, p x i (v x t)
  have hit (x : X) : ∃ t ∈ points (Ω.H (χ x)) (Ω.k (χ x)) (L x), q x t := by
    obtain ⟨t,ht,hd,he⟩ := segment_hit (G := points (Ω.H (χ x)) (Ω.k (χ x)) (L x))
      (detGuard_base (n x) (Ω.k (χ x))) (hp x) (hp' x)
      (by rw [UCost.Initial.size]; exact
        (Nat.add_le_add_right (detGuard_degree (n x) (Ω.k (χ x))) _).trans_lt (hs x))
    rw [detGuard_at] at hd
    exact ⟨t,ht,hd,he⟩
  have test : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ t : (y : Y) → Ω.k (χ (φ y)), UCost.F D t → B D (fun y => q (φ y) (t y)) := by
    intro Y φ D g t ht
    let w (y : Y) := v (φ y) (t y)
    have hw : RCost.Center D w :=
      segmentCost (x := fun y => base (n (φ y)) (Ω.k (χ (φ y)))) (y := fun y => b (φ y))
        (baseRead (hn.comp g)) (hb.comp g) ht
    exact ((Mat.det (A := fun y => Ymat (n (φ y)) (w y))
      (Compute.secondBlock (v := w) (hn.comp g) hw) (hn.comp g)).ne UCost.F.zero).and
      ((h.comp g).allCost (v := w) (hl.comp g) hw)
  obtain ⟨t,ht,_,hq⟩ := pickGrid hL (p := q) test hit
  exact ⟨fun x => v x (t x),segmentCost (x := fun x => base (n x) (Ω.k (χ x))) (y := b)
    (baseRead hn) hb ht,hq⟩

variable [∀ v, CharP (Ω.k v) 2] {sys : (v : Ω.I) → System s 4 ι (Ω.k v)}

theorem Setup.initialize [Fintype ι] [DecidableEq ι] [∀ v, DecidableEq (Ω.k v)]
    (h : Setup E sys) (hn : N E n)
    (ht : ∀ v i, ∃ q, Equivariant ((sys v).tests i) q)
    (hc : ∀ x, ∃ c : Labels (n x) → Ω.k (χ x), (Xmat (n x) c + Ymat (n x) c).det ≠ 0 ∧
      Certified (sys (χ x)) (Frame.start c)) :
    ∃ y : (x : X) → Labels (n x) → Ω.k (χ x), RCost.Center E y ∧
      ∀ x, (Xmat (n x) (y x) + Ymat (n x) (y x)).det ≠ 0 ∧
        Certified (sys (χ x)) (Frame.start (y x)) := by
  obtain ⟨a,ha⟩ := h.limit
  let L x := n x + ((n x*n x + n x*n x)^s * a + a) + 1
  have hL : N E L := (hn.add ((((Compute.labels hn).pow s).mul (.const a)).add
    (.const a))).add (.const 1)
  have hg (x : X) : n x + a < L x :=
    Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  have hs (x : X) : n x + Fintype.card (Block s (Labels (n x))) * a < L x := by
    apply Nat.lt_succ_of_le
    apply Nat.add_le_add_left
    apply le_trans _ (Nat.le_add_right _ _)
    apply Nat.mul_le_mul_right
    simpa [Labels] using (card_blocks (μ := Labels (n x)) (s := s))
  choose c hu hh using hc
  let v x := order (n := n x) (points (Ω.H (χ x)) (Ω.k (χ x)) (L x)) (sys (χ x))
  have hv (x : X) (e) : CertifiedAt (sys (χ x)) (Frame.start (c x)) e (v x e) := by
    obtain ⟨o,ho⟩ := (hh x).2 e
    have he : v x e = o := order_eq (ht (χ x)) (hu x) ho (hh x).1
      (by rw [UCost.Initial.size,ha]; exact hg x)
    exact he.symm ▸ ho
  let p x e u := Regular (sys (χ x)) (v x e) (Frame.frameSlice e u)
  have tp : Conditions E p := h.conditions hL hn
  obtain ⟨u,hu',hok⟩ := chooseFrame (n := n) (p := p) tp hn hL (a := a)
    (fun x e => by rw [← ha (χ x)]; exact Frame.frame_guard e _ _)
    (fun x => (Nat.le_add_left _ _).trans_lt (hg x)) hs
    (fun x e => regular_exists (ht (χ x)) (hu x) (hv x e))
  refine ⟨fun x => restore (u x),restoreRead (u := u) hn hu',?_⟩
  intro x
  obtain ⟨hdet,hreg⟩ := hok x
  exact ⟨restore_nonzero hdet,(hh x).1,
    fun e => ⟨v x e,frame_certified (ht (χ x)) (hv x e) hdet (hreg e)⟩⟩

open Cost.Integral

variable {ℓ : ℕ} {g : Family s 4 ℓ}

def allowance (g : Family s 4 ℓ) :=
  let D := weight g * (6*(2+2*s))
  Fintype.card (Missing (Known s 4)) * D + Fintype.card (Cost.Integral.Address g) * D

theorem allowance_eq {k : Type} [Field k] (h : active k g) :
    guardSize (uniform 1 g k) = allowance g := by
  unfold guardSize guardCost allowance
  rw [uniform_degree _ _ h]

/-- The deterministic program produces a center satisfying the same
initial certificate as the existential reference. -/
theorem start (hn : N E n) (hg : ∀ v, active (Ω.k v) g)
    (hgrade : ∀ v, Graded (specialize (Ω.k v) g))
    (hc : ∀ x, ∃ c : Labels (n x) → Ω.k (χ x), (Xmat (n x) c + Ymat (n x) c).det ≠ 0 ∧
      Certified (canonical 1 (specialize (Ω.k (χ x)) g)) (Frame.start c)) :
    ∃ θ : (x : X) → Labels (n x) → Ω.k (χ x), RCost.Center E θ ∧
      ∀ x, Certified (canonical 1 (specialize (Ω.k (χ x)) g)) (Frame.start (θ x)) := by
  classical
  letI : ∀ v, DecidableEq (Ω.k v) := fun _ => Classical.decEq _
  have h : Setup E (fun v => uniform 1 g (Ω.k v)) :=
    ⟨standardLaw hg,⟨Raw.peers,fun _ => rfl⟩,⟨weight g,fun v => uniform_degree _ _ (hg v)⟩,
      ⟨weight g * 1,fun v => uniform_bound _ _ (hg v)⟩,
      ⟨allowance g,fun v => allowance_eq (hg v)⟩⟩
  have hc' (x : X) : ∃ c : Labels (n x) → Ω.k (χ x), (Xmat (n x) c + Ymat (n x) c).det ≠ 0 ∧
      Certified (uniform 1 g (Ω.k (χ x))) (Frame.start c) := by
    obtain ⟨c,hu,hc₀⟩ := hc x
    exact ⟨c,hu,(cert_iff g (hg (χ x))).mpr hc₀⟩
  obtain ⟨θ,hθ,hs⟩ := h.initialize hn (fun v =>
    UCost.Initial.uniform_equivariant (hg v) (hgrade v)) hc'
  exact ⟨θ,hθ,fun x => (cert_iff g (hg (χ x))).mp (hs x).2⟩

end SEDC.Initial

end
