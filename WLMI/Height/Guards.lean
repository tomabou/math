import WLMI.Height.Bridge

/-!
# Support checks without forming a dense product

Check only the narrow factors, the exceptional columns and the scalar
constraints on each of the remaining columns. This is equivalent to
entrywise domination in the dense chart, once the returned basis test
has succeeded.
-/
noncomputable section
namespace WLMI.Height
open Matrix Finset WLMI.Flag WLMI.Gauss WLMI.Skin

variable {K : Type} [Field K] {n r : ℕ} {C : Board K n r}
  {M : Sq K r} {w : Wt r} {z : Price n} {p : Wt n}

structure Check (C : Board K n r) (p : Wt n) (z : Price n) (M : Sq K r) (w : Wt r) :
    Prop where
  nn : ∀ i, 0 ≤ p i
  left : Upper (C.X*M) p w
  hot : ∀ j, C.active j = true → Board.rd z j = p j ∧
    ∀ i, C.edge i j - C.beta j * (1:Sq K n) i j ≠ 0 → Board.bl z j ≤ p i
  cold : ∀ j, C.active j = false → Board.bl z j = p j ∧
    (C.beta j = 0 ∨ Board.bl z j = Board.rd z j)

theorem check_iff (hb : BasisFor C.Y (Board.rd z) M w) (hf : Wood.Lists C.slots C.active)
    (he : ∀ j, C.active j = true → ∀ i, C.crimson i j = (1:Sq K n) i j) :
    Check C p z M w ↔ C.Respect p z := by
  constructor
  · intro hc
    have hred : Upper C.crimson p (Board.rd z) := by
      intro i j hij
      rw [Board.crimson,← hb.prod C.X,mul_apply] at hij
      obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
      exact (hb.major k j (right_ne_zero_of_mul hk)).trans
        (hc.left i k (left_ne_zero_of_mul hk))
    refine ⟨hf,fun j hj => ⟨(hc.hot j hj).1,he j hj⟩,hc.cold,?_,hc.nn⟩
    rintro i ⟨j,_|_⟩ hij
    · change C.edge i j - C.beta j * C.crimson i j ≠ 0 at hij
      cases hj : C.active j
      · rw [Board.edge_off hj] at hij
        obtain ⟨heq,hor⟩ := hc.cold j hj
        by_cases hi : i = j
        · subst i; exact heq.le
        rw [one_apply,ite_eq_right hi,zero_sub,neg_ne_zero] at hij
        have hn := left_ne_zero_of_mul hij
        exact (hor.resolve_left hn).le.trans (hred i j (right_ne_zero_of_mul hij))
      · rw [he j hj i] at hij
        exact (hc.hot j hj).2 i hij
    · exact hred i j hij
  · intro hc
    refine ⟨hc.nn,hb.left hc.nn (fun i j hi => hc.bound i (j,true) hi),?_,hc.cold⟩
    intro j hj
    refine ⟨(hc.live j hj).1,?_⟩
    intro i hi
    rw [← he j hj i] at hi
    exact hc.bound i (j,false) hi


section
variable [DecidableEq K] {m t : ℕ}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
/-- The concrete elimination kit always supplies a selecting lens. -/
theorem kit_selects {u : ℕ} (P : Scheme K (2*(r+r)) u) (hu : 0 < u) (hr : 0 < r)
    (n : ℕ) : Selects (Skin.kit P hu hr n).lens :=
  lens_selects P hu hr n

theorem WideGate.test {L : Lens K (n+m) r t} {i : Fin (n+m)}
    {A : Pack K (n+m) r} {d : Memo n} {x : Vec K m}
    (hd : (Skin.corner A d.1 x).det ≠ 0) :
    WideGate L i A d x ↔
    let D := plan i A d.1 x
    let y := see L D d.2.1
    let z := Flag.stretch d.2.1 y
    let N := L.find D.Y (Board.rd z)
    Check D (target d.1 d.2.1 y) z N.1 N.2 := by
  have hp := Board.placed i hd
  dsimp only [WideGate]
  rw [and_iff_right hd]
  exact (check_iff (L.ok _ _) hp.list hp.unit).symm

end
end WLMI.Height
end
