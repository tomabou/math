import Rank2.Internal.Persistent
import Rank2.Internal.Witness

/-! Cleared polynomial checks for active endpoint and interaction
conditions on the shifted tables. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Pencil Transfer
variable {K L : Type} [Field K] [Field L] {m d : ℕ}
  {a : Left m K} {b : Right m K} {C : Mid m K} {s : Support m} {t : Fin m → K}
  {i j : Fin m}

section Cleared


def cPoly (B : Mid m K) (s : Support m) (t : Fin m → K) :=
  den B s t • B.map (MvPolynomial.C : K →+* Pol m K) + B.map (MvPolynomial.C : K →+* Pol m K) * cleared B s t * B.map (MvPolynomial.C : K →+* Pol m K)

def lPoly (a : Left m K) (B : Mid m K) (s : Support m) (t : Fin m → K) :=
  den B s t • a.map (MvPolynomial.C : K →+* Pol m K) + a.map (MvPolynomial.C : K →+* Pol m K) * cleared B s t * B.map (MvPolynomial.C : K →+* Pol m K)

def rPoly (B : Mid m K) (b : Right m K) (s : Support m) (t : Fin m → K) :=
  den B s t • b.map (MvPolynomial.C : K →+* Pol m K) + B.map (MvPolynomial.C : K →+* Pol m K) * cleared B s t * b.map (MvPolynomial.C : K →+* Pol m K)

def wedgePoly (B : Mid m K) (b : Right m K) (s : Support m) (t : Fin m → K)
    (i j : Fin m) :=
  let U := rPoly B b s t
  let V := block (cPoly B s t) i j * col U j
  U (i,0) () * V 1 () - U (i,1) () * V 0 ()

theorem cPoly_degree (l : Fin m) : Mdeg l (cPoly C s t) 3 := by
  apply Mdeg.add
  · exact ((Mdeg.const l C).smul (den_degree _ _ _ _)).mono (by decide)
  · exact ((Mdeg.const l C).mul (cleared_degree _ _ _ _)).mul (Mdeg.const _ _)

theorem lPoly_degree (l : Fin m) : Mdeg l (lPoly a C s t) 3 := by
  apply Mdeg.add
  · exact ((Mdeg.const l a).smul (den_degree _ _ _ _)).mono (by decide)
  · exact ((Mdeg.const l a).mul (cleared_degree _ _ _ _)).mul (Mdeg.const _ _)

theorem rPoly_degree (l : Fin m) : Mdeg l (rPoly C b s t) 3 := by
  apply Mdeg.add
  · exact ((Mdeg.const l b).smul (den_degree _ _ _ _)).mono (by decide)
  · exact ((Mdeg.const l C).mul (cleared_degree _ _ _ _)).mul (Mdeg.const _ _)

theorem wedgePoly_degree (l : Fin m) : Bdeg l (wedgePoly C b s t i j) 9 := by
  have hu : Mdeg l (block (cPoly C s t) i j) 3 := fun p q => cPoly_degree _ _ _
  have hv : Mdeg l (col (rPoly C b s t) j) 3 := fun p q => rPoly_degree _ _ _
  apply Bdeg.sub
  · exact (rPoly_degree l _ _).mul ((hu.mul hv) 1 ())
  · exact (rPoly_degree l _ _).mul ((hu.mul hv) 0 ())

end Cleared

section Map
variable {g : Pol m K →+* L} {f : K →+* L} {X S : Mid m L}

private theorem smul_map {I J : Type} (g : Pol m K →+* L) (p : Pol m K)
    (A : Matrix I J (Pol m K)) : (p • A).map g = g p • A.map g := by
  ext i j
  simp

theorem cPoly_map (hf : g.comp MvPolynomial.C = f)
    (hX : (scale (variableAt s t)).map g = X) (h : Resolves (C.map f) X S) :
    (cPoly C s t).map g = g (den C s t) • advance (C.map f) S := by
  simp only [cPoly,Matrix.map_add _ (map_add g),smul_map,coeff_map hf,Matrix.map_mul,
    cleared_map hf hX h,Matrix.mul_smul,Matrix.smul_mul,advance,smul_add]

theorem lPoly_map (hf : g.comp MvPolynomial.C = f)
    (hX : (scale (variableAt s t)).map g = X) (h : Resolves (C.map f) X S) :
    (lPoly a C s t).map g = g (den C s t) • moveL (C.map f) S (a.map f) := by
  simp only [lPoly,Matrix.map_add _ (map_add g),smul_map,coeff_map hf,Matrix.map_mul,
    cleared_map hf hX h,Matrix.mul_smul,Matrix.smul_mul,moveL,smul_add]

theorem rPoly_map (hf : g.comp MvPolynomial.C = f)
    (hX : (scale (variableAt s t)).map g = X) (h : Resolves (C.map f) X S) :
    (rPoly C b s t).map g = g (den C s t) • moveR (C.map f) S (b.map f) := by
  simp only [rPoly,Matrix.map_add _ (map_add g),smul_map,coeff_map hf,Matrix.map_mul,
    cleared_map hf hX h,Matrix.mul_smul,Matrix.smul_mul,moveR,smul_add]

theorem wedgePoly_map (hf : g.comp MvPolynomial.C = f)
    (hX : (scale (variableAt s t)).map g = X) (h : Resolves (C.map f) X S) :
    g (wedgePoly C b s t i j) = g (den C s t)^3 *
      wedge (advance (C.map f) S) (moveR (C.map f) S (b.map f)) i j := by
  have hu (p : Line m) : g (rPoly C b s t p ()) =
      g (den C s t) * moveR (C.map f) S (b.map f) p () :=
    congrFun (congrFun (rPoly_map (b := b) hf hX h) p) ()
  have hv (p q : Line m) : g (cPoly C s t p q) =
      g (den C s t) * advance (C.map f) S p q :=
    congrFun (congrFun (cPoly_map hf hX h) p) q
  simp only [wedgePoly,wedge, Matrix.mul_apply,Fin.sum_univ_two,col_apply,block_apply,
    map_add,map_sub,map_mul,hu,hv]
  ring

end Map

end Rank2.Internal
