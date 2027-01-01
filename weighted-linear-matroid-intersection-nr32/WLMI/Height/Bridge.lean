import WLMI.Height.Tables
import WLMI.Pairs.SkinCall

/-!
# The actual factored representation and its guarded recursive transitions

The table sent to a child and the table resumed by its parent have the
same bit budget. In particular the bounds do not grow multiplicatively
with the number of calls or the number of cuts in one call.
-/
noncomputable section
namespace WLMI.Height
open Finset Function Matrix WLMI.Flag WLMI.Skin WLMI.Gauss

variable {K : Type} [Field K] {g : Gauge K} {n m r b l B t : ℕ}

/-- Both projective invariants, including the reserve for later mixtures. -/
structure Panels (g : Gauge K) (l B : ℕ) (D : Family K n) (X : Mat K n r)
    (Y : Mat K r n) : Prop where
  left : ∃ b, Frame g (side D X) b ∧ b+n*(l+g.loss+1) ≤ B
  right : Frame g (side Y (1 : Sq K r)) B

def PackOK (g : Gauge K) (l B : ℕ) (A : Pack K n r) : Prop :=
  Panels g l B (view A) A.1 A.2.1 ∧ Letters g A.2.2 l

def BoardOK (g : Gauge K) (l B : ℕ) (C : Board K n r) : Prop :=
  Panels g l B C.showA C.X C.Y

theorem Panels.change {D : Family K n} {X : Mat K n r} {Y : Mat K r n}
    (h : Panels g l B D X Y) {P : Sq K n} (hp : P.det ≠ 0) :
    Panels g l B (P*D) (P*X) Y := by
  obtain ⟨b,hf,hb⟩ := h.left
  exact ⟨⟨b,hf.panelRow hp,hb⟩,h.right⟩

theorem PackOK.start {A : Pack K n r} (h : Table g (side (view A) A.1) b)
    (hy : Table g (side A.2.1 (1 : Sq K r)) b) (hx : Letters g A.2.2 l) :
    PackOK g l (n*(b+g.loss+n)+n*(l+g.loss+1)+r*(b+g.loss+r)) A := by
  have h₁ := h.frame
  have h₂ := hy.frame
  rw [Fintype.card_fin] at h₁ h₂
  exact ⟨⟨⟨_,h₁,Nat.le_add_right _ _⟩,h₂.mono (Nat.le_add_left _ _)⟩,hx⟩

theorem PackOK.entries {A : Pack K n r} (h : PackOK g l B A) :
    Table g (side (view A) A.1) B ∧ Table g A.2.1 B := by
  obtain ⟨b,hf,hb⟩ := h.1.left
  have he : mixture (side (view A) A.1) (fun i => Sum.inl (i,false))
      (fun i => Sum.inl (i,true)) A.2.2 = 1 := gross_id A
  have ht := hf.mixedEntries h.2 he
  rw [Fintype.card_fin] at ht
  exact ⟨ht.relax hb,h.1.right.withId⟩

theorem PackOK.dense {A : Pack K n r} (h : PackOK g l B A) :
    DenseOK g l B (view A) := by
  obtain ⟨b,hf,hb⟩ := h.1.left
  exact ⟨⟨b,hf.select Sum.inl,hb⟩,h.entries.1.select Sum.inl⟩

theorem PackOK.permute {A : Pack K n r} (h : PackOK g l B A) (e : Fin n ≃ Fin n) :
    PackOK g l B (Skin.restrict A e) := by
  obtain ⟨b,hf,hb⟩ := h.1.left
  have hl := hf.relabel e (Sum.map (hue e) (id : Fin r → Fin r))
  have hr := h.1.right.select (Sum.map e (id : Fin r → Fin r))
  refine ⟨⟨⟨b,?_,hb⟩,?_⟩,h.2.comp e⟩
  · rw [view_label]
    convert hl using 1
    ext i j; cases j <;> rfl
  · convert hr using 1
    ext i j; cases j <;> rfl

section
variable [DecidableEq K] {A : Pack K (n+m) r} {x : Vec K (n+m)}

/-- Transfer through the actual recursive entry point, retaining the implicit
auxiliary columns in the determinant calculation. -/
theorem PackOK.down (h : PackOK g l B A) (hx : Letters g x l)
    (hd : (gross (view A) x).det ≠ 0) :
    PackOK g l B (Skin.first A x : Pack K n r) := by
  let e := slot n m
  let G := gross (view A) x
  let X := A.1
  have hn : (gross (divide (n:=n) (m:=m) (view A)) (x ∘ e)).det ≠ 0 := by
    rw [divide,gross_label,det_submatrix_equiv_self]
    exact hd
  obtain ⟨b,hf,hb⟩ := h.1.left
  have hl : Frame g (side (divide (n:=n) (m:=m) (view A)) (X.submatrix e id)) b := by
    convert hf.relabel e (Sum.map (hue e) (id : Fin r → Fin r)) using 1
    ext i j; cases j <;> rfl
  have ht := hl.projectedWith (hx.comp e) hn
  rw [Fintype.card_fin] at ht
  have hx' : (renew A x).1 = G⁻¹ * X := by
    rw [Skin.gross_eq] at hd
    unfold G X
    rw [Skin.gross_eq,invert_through _ _ hd]
    rfl
  have he :
      (gross (divide (n:=n) (m:=m) (view A)) (x ∘ e))⁻¹ * X.submatrix e id =
        (G⁻¹ * X).submatrix e id := by
    rw [divide,gross_label,Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv]
  rw [he] at ht
  refine ⟨⟨⟨b+m*(l+g.loss+1),?_,?_⟩,?_⟩,hx.comp (lo m)⟩
  · rw [Skin.first_eq hd,Flag.quotient_eq]
    change Frame g (side _ ((renew A x).1.submatrix (lo m) id)) _
    rw [hx']
    exact ht
  · rw [add_mul] at hb; omega
  · convert h.1.right.select (Sum.map (lo m) (id : Fin r → Fin r)) using 1
    ext i j; cases j <;> rfl

end

theorem PackOK.setup {A : Pack K n r} {a : Colors n} {y : Vec K n}
    {f : Fin r → Fin n} (h : PackOK g l B A)
    (hf : Wood.Lists f a) (hd : (anchor A a y).det ≠ 0) :
    BoardOK g l B (Skin.setup A a y f) := by
  have hx : (Skin.setup A a y f).X = (anchor A a y)⁻¹ * A.1 := by
    simp only [Skin.setup,Board.X,Wood.pair_ok (anchor_formula hf) hd]
  unfold BoardOK
  rw [setup_ok hf hd,hx]
  apply h.1.change
  rw [det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hd

theorem BoardOK.rebase {C : Board K n r} {v : Vec K n} (h : BoardOK g l B C)
    (hv : Letters g v l) (hd : (gross C.showA v).det ≠ 0) :
    PackOK g l B (C.rebase v) := by
  have hx : (C.rebase v).1 = (gross C.showA v)⁻¹ * C.X := by
    simp only [Board.rebase,Wood.pair_ok (C.gross_eq v).symm hd]
  refine ⟨?_,hv⟩
  rw [Board.rebase_ok hd,hx]
  apply h.change
  rw [det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hd

/-- Selection is required even for zero-price columns. A basis contract
that identifies only the positive-price columns need not control heights. -/
def Chosen (Y : Mat K r n) (M : Sq K r) : Prop :=
  ∃ f : Fin r → Fin n ⊕ Fin r, cols (side Y 1) f = M

theorem core_chosen (Y : Mat K r n) (q : Wt n) (v : Fin r → Fin (n+r)) :
    Chosen Y (Skin.core Y q v).1 := by
  refine ⟨(slot n r).symm ∘ v,?_⟩
  ext i j
  change side Y 1 i ((slot n r).symm (v j)) = guide Y i (v j)
  obtain ⟨k,hk⟩ := (slot n r).surjective (v j)
  rw [← hk,Equiv.symm_apply_apply]
  cases k with
  | inl k => exact (Wood.side_lo Y (1 : Sq K r) i k).symm
  | inr k => exact (Wood.side_hi Y (1 : Sq K r) i k).symm

theorem BoardOK.trim {C : Board K n r} {s : Wt n} {z : Price n}
    {N : Sq K r} {d : Wt r} (h : BoardOK g l B C)
    (hr : C.Respect s z) (hb : BasisFor C.Y (Board.rd z) N d) (hs : Chosen C.Y N) :
    BoardOK g l B (C.trim s z N d) := by
  obtain ⟨b,hf,hb'⟩ := h.left
  obtain ⟨f,hf'⟩ := hs
  have hX := hb.left (X:=C.X) hr.nn (fun i j he => hr.bound i (j,true) he)
  have ht := hf.factors h.right (r:=fun j => (j,true)) (fun _ _ => rfl)
    hf' hb.regular hr.bound hX hb.major
  unfold BoardOK
  rw [hr.trim_ok hb]
  exact ⟨⟨b,ht.1,hb'⟩,ht.2⟩

section
variable [DecidableEq K]

def Selects (L : Lens K n r t) := ∀ Y q, Chosen Y (L.find Y q).1

theorem lens_selects {u : ℕ} (P : Scheme K (2*(r+r)) u) (hu : 0 < u) (hr : 0 < r)
    (n : ℕ) : Selects (Skin.lens P hu hr n) := by
  intro Y q
  exact core_chosen Y q ((Skin.picker P hu hr (show r ≤ n+r by omega)).1 (guide Y) (zeros q r))

/-- The guard is a property of the propagated chart, independent of the
auxiliary hint computation. -/
def WideGate (L : Lens K (n+m) r t) (i : Fin (n+m)) (A : Pack K (n+m) r)
    (d : Memo n) (x : Vec K m) : Prop :=
  (Skin.corner A d.1 x).det ≠ 0 ∧
    let D := plan i A d.1 x
    let y := see L D d.2.1
    D.Respect (target d.1 d.2.1 y) (stretch d.2.1 y)

variable {L : Lens K (n+m) r t} {i : Fin (n+m)}
  {A : Pack K (n+m) r} {d : Memo n} {x : Vec K m}

theorem WideGate.ofReliable
    (hr : Reliable (divide (view A)) (pick d.1) x)
    (hp : Dom (project (law (divide (view A)))) (pick d.1) d.2.1)
    (hn : ∀ e, 0 ≤ d.2.1 e) : WideGate L i A d x := by
  refine ⟨Skin.regular hr,?_⟩
  dsimp only
  rw [see_ok L (Board.placed i (Skin.regular hr)),plan_eq i (Skin.regular hr)]
  exact Skin.respect i hr hp hn

theorem PackOK.rise (h : PackOK g l B A) (hs : Selects L) (hd : WideGate L i A d x)
    (w : Wt (n+m)) (a : Colors (n+m)) (C E : ℝ) :
    BoardOK g l B (Skin.rise L i A d w a C E x).1 := by
  have hp : BoardOK g l B (plan i A d.1 x) :=
    h.setup (plan_lists i hd.1) hd.1
  exact hp.trim hd.2 (L.ok ..) (hs ..)

/-- The actual two-step return function. The child can supply any memo for
which the guard passes, even if it gave an incorrect tentative answer. -/
theorem PackOK.up (h : PackOK g l B A) (hs : Selects L) (hd : WideGate L i A d x)
    (w : Wt (n+m)) (a : Colors (n+m)) (C E : ℝ) {v : Vec K (n+m)}
    (hv : Letters g v l)
    (hn : (gross (Skin.rise L i A d w a C E x).1.showA v).det ≠ 0) :
    PackOK g l B (Skin.narrow (Skin.rise L i A d w a C E x) v).1 :=
  (h.rise hs hd w a C E).rebase hv hn

end
end WLMI.Height
end
