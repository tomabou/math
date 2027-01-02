import SEDC.Initial
import SEDC.ComputeNormalized
import WeightedEdmonds.Tables.Sampling

/-!
# Uniform cost of the frame tests

A numerical test can use the two matrices of a frame even at singular
frames. A separate determinant test restricts the search for each order
to frames whose second matrix is invertible.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Initial
open UCost UCost.Local WScaling.Polynomial
open WSlope WSlope.Global WSlope.Param WSlope.LocalEval
open UCost.Initial (Conditions lineEx points)

variable {Ω : Spec} {X Y ι : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {φ : Y → X} {D : Env Ω (χ ∘ φ)} {n L : X → ℕ} {s : ℕ}
    {B₀ R : (x : X) → Square (n x) (Ω.k (χ x))}
    {u : (x : X) → Labels (n x) → Ω.k (χ x)}
    {e : (x : X) → Block s (Labels (n x))}
    {sys : (v : Ω.I) → System s 4 ι (Ω.k v)}

theorem pairRead (hn : N E n) (hb : Mat E B₀) (hr : Mat E R) :
    RCost.Center E (fun x => pair (B₀ x) (R x)) :=
  appendRead (v := fun x => WScaling.Polynomial.pack (B₀ x))
    (y := fun x => WScaling.Polynomial.pack (R x))
    (hn.mul hn) (packRead hn hb) (packRead hn hr)

theorem baseRead (hn : N E n) :
    RCost.Center E (fun x => base (n x) (Ω.k (χ x))) :=
  pairRead (B₀ := fun _ => 0) (R := fun _ => 1) hn Mat.zero Mat.one

theorem restoreRead (hn : N E n) (hu : RCost.Center E u) :
    RCost.Center E (fun x => restore (u x)) :=
  pairRead (B₀ := fun x => Xmat (n x) (u x))
    (R := fun x => (Ymat (n x) (u x))⁻¹ - Xmat (n x) (u x)) hn
    (Compute.firstBlock (v := u) hn hu)
    (Mat.sub (A := fun x => (Ymat (n x) (u x))⁻¹) (B := fun x => Xmat (n x) (u x))
      (Mat.inv (A := fun x => Ymat (n x) (u x)) (Compute.secondBlock (v := u) hn hu) hn)
      (Compute.firstBlock (v := u) hn hu))

theorem frameRead (hn : N E n) (he : Sparse.Frame E e) (hu : RCost.Center E u) :
    UCost.Local.Center E (fun x => Frame.frameSlice (e x) (u x)) :=
  Compute.normFrame (e := e) (B := fun x => Xmat (n x) (u x))
    (R := fun x => Ymat (n x) (u x)) hn he
    (Compute.firstBlock (v := u) hn hu) (Compute.secondBlock (v := u) hn hu)

variable [Fintype ι]

/-- The fixed system has a common finite test support and loop bounds. -/
structure Setup (E : Env Ω χ) (sys : (v : Ω.I) → System s 4 ι (Ω.k v)) : Prop where
  laws : ∀ i, Law E (fun v => (sys v).tests i)
  peers : ∃ q, ∀ v, (sys v).peers = q
  degree : ∃ D, ∀ v, testDegree (sys v).tests = D
  bound : ∃ b, ∀ v, (sys v).bound = b
  limit : ∃ a, ∀ v, guardSize (sys v) = a

theorem Setup.comp (h : Setup E sys) (g : From E φ D) : Setup D sys :=
  ⟨fun i => (h.laws i).comp g, h.peers, h.degree, h.bound, h.limit⟩

theorem Setup.rules (h : Setup E sys) : ∃ ℓ, Rules E (fun v => (sys v).tests) ℓ := by
  obtain ⟨D,hD⟩ := h.degree
  exact ⟨D,h.laws,fun v i m hm => (testDegree_bound _ i m hm).trans_eq (hD v)⟩

variable {S : (x : X) → Slice 1 (WSlope.Global.Local s 4) (Ω.k (χ x))}

theorem Setup.regularCost [DecidableEq ι] (h : Setup E sys)
    (hs : UCost.Local.Center E S)
    {r : X → ι → ℕ} (hr : ∀ i, N E (fun x => r x i)) :
    B E (fun x => Regular (sys (χ x)) (r x) (S x)) := by
  obtain ⟨q,hq⟩ := h.peers
  obtain ⟨ℓ,H⟩ := h.rules
  apply B.congr (p := fun x =>
    (∀ i, ∃ j ∈ (sys (χ x)).peers i, knownReduced (S x) (sys (χ x)).tests (r x) j ≠ 0) ∧
    Good (Known s 4) (knownReduced (S x) (sys (χ x)).tests (r x)))
  · apply B.and _ (goodCost (Known s 4) (.const 1) hs H hr)
    simp only [hq]
    apply B.all_const
    intro i
    apply B.ex_const
    intro j
    apply (B.const (j ∈ q i)).and
    simp only [knownReduced,center_nonzero (H.degree _ j)]
    apply B.ex_const
    exact fun _ => (centerCost (.const 1) hs (h.laws j) (hr j) _).ne UCost.F.zero
  · exact fun _ => ⟨fun a => ⟨a.1,a.2⟩,fun a => ⟨a.attained,a.good⟩⟩

variable [∀ v, DecidableEq (Ω.k v)]

theorem Setup.occupiedCost (h : Setup E sys) (hs : UCost.Local.Center E S)
    {r : X → ℕ} (hr : N E r) (i : ι) :
    B E (fun x => occupied (S x) (sys (χ x)).tests (sys (χ x)).peers i (r x) = true) := by
  obtain ⟨q,hq⟩ := h.peers
  obtain ⟨ℓ,H⟩ := h.rules
  simp only [hq,occupied,List.any_eq_true,decide_eq_true_eq]
  apply B.ex_const
  intro j
  apply (B.const (j ∈ q i)).and
  simp only [center_nonzero (H.degree _ j)]
  apply B.ex_const
  exact fun _ => (centerCost (.const 1) hs (h.laws j) hr _).ne UCost.F.zero

theorem Setup.visibleCost (h : Setup E sys) (hL : N E L) (hn : N E n)
    (he : Sparse.Frame E e) {r : X → ℕ} (hr : N E r) (i : ι) :
    B E (fun x => visible (points (Ω.H (χ x)) (Ω.k (χ x)) (L x))
      (sys (χ x)) (e x) i (r x) = true) := by
  obtain ⟨a,ha⟩ := h.limit
  simp only [visible,decide_eq_true_eq]
  refine (lineEx (a := a) (Compute.labels hn) hL
    (x := fun x => base (n x) (Ω.k (χ x))) (baseRead hn)
    (p := fun x y => (Ymat (n x) y).det ≠ 0 ∧
      occupied (Frame.frameSlice (e x) y) (sys (χ x)).tests (sys (χ x)).peers i (r x) = true)
    ?_).congr (fun x => ?_)
  swap
  · dsimp only
    rw [ha]
  intro Y φ D g v hv
  apply (Mat.det (A := fun y => Ymat (n (φ y)) (v y))
    (Compute.secondBlock (v := v) (hn.comp g) hv) (hn.comp g)).ne UCost.F.zero |>.and
  exact (h.comp g).occupiedCost
    (frameRead (u := v) (hn.comp g) (e := fun y => e (φ y)) (he.comp g) hv) (hr.comp g) i

theorem Setup.orderCost (h : Setup E sys) (hL : N E L) (hn : N E n)
    (he : Sparse.Frame E e) (i : ι) :
    N E (fun x => order (points (Ω.H (χ x)) (Ω.k (χ x)) (L x)) (sys (χ x)) (e x) i) := by
  obtain ⟨b,hb⟩ := h.bound
  simp only [order,← firstList,hb]
  apply N.first (.const _)
  intro Y φ D g r hr
  exact (h.comp g).visibleCost (hL.comp g) (hn.comp g) (e := fun y => e (φ y))
    (he.comp g) hr i

theorem Setup.conditions [DecidableEq ι] (h : Setup E sys) (hL : N E L) (hn : N E n) :
    Conditions E (fun x (e : Block s (Labels (n x))) u =>
      Regular (sys (χ x)) (order (points (Ω.H (χ x)) (Ω.k (χ x)) (L x)) (sys (χ x)) e)
        (Frame.frameSlice e u)) := by
  constructor
  intro Y φ D g e he v hv
  apply (h.comp g).regularCost (frameRead (u := v) (hn.comp g) (e := e) he hv)
  exact (h.comp g).orderCost (hL.comp g) (hn.comp g) (e := e) he

end SEDC.Initial

end
