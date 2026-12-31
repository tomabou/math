import Rank2.Forest.Secondary
import Rank2.Internal.Moves

/-! Polynomial checks for both possible final determinants.
Each denominator has coordinate degree at most two and the cleared
secondary determinant has coordinate degree at most twelve. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Pencil Transfer

variable {K L : Type} [Field K] [Field L] {m : ℕ}
    {C : Mid m K} {b : Right m K} {s : Support m} {t : Fin m → K} {i j : Fin m}
    {g : Pol m K →+* L} {f : K →+* L} {X S : Mid m L}

def secondaryPoly (C : Mid m K) (b : Right m K) (s : Support m) (t : Fin m → K)
    (i j : Fin m) :=
  let U := rPoly C b s t
  let V := block (cPoly C s t) i j * (block (cPoly C s t) j j * col U j)
  U (i,0) () * V 1 () - U (i,1) () * V 0 ()

theorem secondary_degree (r : Fin m) : Bdeg r (secondaryPoly C b s t i j) 12 := by
  have ha : Mdeg r (block (cPoly C s t) i j) 3 := fun _ _ => cPoly_degree _ _ _
  have hb : Mdeg r (block (cPoly C s t) j j) 3 := fun _ _ => cPoly_degree _ _ _
  have hc : Mdeg r (col (rPoly C b s t) j) 3 := fun _ _ => rPoly_degree _ _ _
  exact Bdeg.sub ((rPoly_degree r _ _).mul ((ha.mul (hb.mul hc)) 1 ()))
    ((rPoly_degree r _ _).mul ((ha.mul (hb.mul hc)) 0 ()))

theorem primary_map (hf : g.comp MvPolynomial.C = f)
    (hX : (scale (variableAt s t)).map g = X) (h : Resolves (C.map f) X S) :
    g (wedgePoly C b s t i j) = g (den C s t)^3 *
      orient (advance (C.map f) S) (moveR (C.map f) S (b.map f)) i j := by
  rw [wedgePoly_map hf hX h,orient,wedge_formula]
  rfl

theorem secondary_map (hf : g.comp MvPolynomial.C = f)
    (hX : (scale (variableAt s t)).map g = X) (h : Resolves (C.map f) X S) :
    g (secondaryPoly C b s t i j) = g (den C s t)^4 *
      secondOrient (advance (C.map f) S) (moveR (C.map f) S (b.map f)) i j := by
  let z := g (den C s t)
  let A := advance (C.map f) S
  let v := moveR (C.map f) S (b.map f)
  have hu (p : Line m) : g (rPoly C b s t p ()) = z * v p () :=
    congrFun (congrFun (rPoly_map (b := b) hf hX h) p) ()
  have hb (p q) : (block (cPoly C s t) p q).map g = z • block A p q := by
    change block ((cPoly C s t).map g) p q = _
    rw [cPoly_map hf hX h]
    rfl
  have hv : (col (rPoly C b s t) j).map g = z • col v j := by
    change col ((rPoly C b s t).map g) j = _
    rw [rPoly_map hf hX h]
    rfl
  let V := block (cPoly C s t) i j *
    (block (cPoly C s t) j j * col (rPoly C b s t) j)
  have he : V.map g = z • z • z • (block A i j * (block A j j * col v j)) := by
    simp only [V,Matrix.map_mul,hb,hv,Matrix.smul_mul,Matrix.mul_smul]
  have he' (k : Fin 2) : g (V k ()) =
      z * (z * (z * (block A i j * (block A j j * col v j)) k ())) :=
    congrFun (congrFun he k) ()
  change g (rPoly C b s t (i,0) () * V 1 () - rPoly C b s t (i,1) () * V 0 ()) =
    z^4 * secondOrient A v i j
  rw [map_sub,map_mul,map_mul,hu,hu,he',he',secondOrient,wedge_formula]
  simp only [col_apply]
  ring

end Rank2.Forest
