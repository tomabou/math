import Rank2.Internal.Focus
import Rank2.Internal.Special

/-! A two-coordinate direction exposing the minor can be selected on a
fixed grid over the base field. We clear the determinant of the first
step separately, so that numerical evaluation can use two pivots. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Pencil Transfer Bridge
open Plain (signal)

variable {m d : ℕ} {K L : Type} [Field K] [Field L]
    {a : Left m K} {C : Mid m K} {b : Right m K}
    {s : Fin 6 → Fin m} {p : Support m}
    {f : K →+* L} {g : Pol m K →+* L} {y : Fin m → L} {S : Mid m L}
    {z : Fin d → K} {u v : K}

def minor {R : Type} [CommRing R] (a : Left m R) (C : Mid m R) (b : Right m R)
    (s : Fin 6 → Fin m) :=
  signal a C b (s 2) (s 3) * signal a C b (s 0) (s 1) -
    signal a C b (s 2) (s 1) * signal a C b (s 0) (s 3)

def numer (a : Left m K) (C : Mid m K) (b : Right m K)
    (s : Fin 6 → Fin m) (p : Support m) :=
  minor (lPoly a C p 0) (cPoly C p 0) (rPoly C b p 0) s

theorem numer_degree (a : Left m K) (C : Mid m K) (b : Right m K)
    (s : Fin 6 → Fin m) (p : Support m) (k : Fin m) :
    Bdeg k (numer a C b s p) 18 := by
  have hh (i j : Fin m) :
      Bdeg k (signal (lPoly a C p 0) (cPoly C p 0) (rPoly C b p 0) i j) 9 := by
    have hl : Mdeg k (row (lPoly a C p 0) i) 3 := fun _ _ => lPoly_degree _ _ _
    have hc : Mdeg k (block (cPoly C p 0) i j) 3 := fun _ _ => cPoly_degree _ _ _
    have hr : Mdeg k (col (rPoly C b p 0) j) 3 := fun _ _ => rPoly_degree _ _ _
    exact ((hl.mul hc).mul hr) () ()
  exact ((hh _ _).mul (hh _ _)).sub ((hh _ _).mul (hh _ _))

theorem numer_map (a : Left m K) (b : Right m K) (s : Fin 6 → Fin m)
    (hf : g.comp MvPolynomial.C = f)
    (hy : (scale (variableAt p (0 : Fin m → K))).map g = scales y)
    (hr : Resolves (C.map f) (scales y) S) :
    g (numer a C b s p) = (g (den C p 0)) ^ 6 *
      minor (moveL (C.map f) S (a.map f)) (advance (C.map f) S)
        (moveR (C.map f) S (b.map f)) s := by
  simp only [numer,minor,map_sub,map_mul,Plain.signal_map,lPoly_map hf hy hr,cPoly_map hf hy hr,
    rPoly_map hf hy hr,Plain.signal_smul]
  ring

theorem numer_ne (h : Expose.Minor a C b (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)) :
    numer a C b s (pairMask (s 5) (s 4)) ≠ 0 := by
  obtain ⟨L,hl,f,v,w,S,hr,hh⟩ := h
  let p := pairMask (s 5) (s 4)
  let x := spike (s 5) v + spike (s 4) w
  let g : Pol m K →+* L := MvPolynomial.eval₂Hom f x
  have hx : Supported p x := by
    intro i he
    simp [p,pairMask] at he
    simp [x,spike_apply,he]
  have hf : g.comp MvPolynomial.C = f := by ext a; simp [g]
  have hX : (scale (variableAt p (0 : Fin m → K))).map g = scales x := by
    rw [scale_map,scale_field]
    congr 1
    funext i
    unfold Supported at hx
    cases hi : p i <;> simp [variableAt,g,hi,hx]
  have hd : g (den C p 0) ≠ 0 := by
    rw [den_map C hf hX,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det]
    exact hr.regular
  intro he
  have ht := numer_map a b s hf hX hr
  change numer a C b s p = 0 at he
  rw [he,map_zero] at ht
  exact (mul_ne_zero (pow_ne_zero 6 hd) (sub_ne_zero.mpr hh)) ht.symm

def Direction (M : Surface m K) (s : Fin 6 → Fin m) (u v : K) :=
  let N := M.update (s 5) u
  let O := N.update (s 4) v
  M.det (s 5) u ≠ 0 ∧ N.det (s 4) v ≠ 0 ∧ minor O.lhs O.mid O.rhs s ≠ 0

theorem choose_direction (h : Expose.Minor a C b (s 0) (s 1) (s 2) (s 3) (s 4) (s 5))
    (hz : Function.Injective z) (hd : 22 < d) :
    ∃ i : Fin d, ∃ j : Option (Fin d),
      Direction (Surface.initial a C b) s (z i) (j.elim 0 z) := by
  let l := s 5
  let k := s 4
  let p := pairMask l k
  let q := pairMask l l
  have hn : den C q 0 * den C p 0 * numer a C b s p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (den_ne_zero _ _ _) (den_ne_zero _ _ _)) (numer_ne h)
  obtain ⟨c,hc⟩ := grid_eval_ne _ hn hz hd fun i =>
    ((den_degree i _ _ _).mul (den_degree i _ _ _)).mul (numer_degree _ _ _ _ _ _)
  let x := z ∘ c
  let j := if k = l then none else some (c k)
  let u := z (c l)
  let v := j.elim 0 z
  have hq : deltaPoint q (0 : Fin m → K) x = spike l u := by
    funext i; by_cases e : i = l <;> simp [deltaPoint,q,pairMask,masked,e,spike_apply,x,u]
  have hp : deltaPoint p (0 : Fin m → K) x = spike l u + spike k v := by
    funext i
    by_cases e : k = l
    · simp [e,deltaPoint,p,masked,pairMask,j,spike_apply,x,u,v]
      split <;> simp_all only
    by_cases h₁ : i = l
    · simp [h₁,Ne.symm e,deltaPoint,p,pairMask,masked,spike_apply,x,u]
    by_cases h₂ : i = k <;>
      simp [h₁,h₂,e,deltaPoint,p,pairMask,masked,spike_apply,x,u,v,j]
  change MvPolynomial.eval x _ ≠ 0 at hc
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at hc
  have hr := regular_eval hc.1.1
  have hr' := regular_eval hc.1.2
  rw [hq] at hr
  let h₁ := of_regular hr
  rw [hp,scales_add] at hr'
  have h₂ := after_regular h₁ hr'
  have hs := h₁.compose (of_regular h₂)
  have hscale := scale_eval p (0 : Fin m → K) x
  rw [hp] at hscale
  rw [← scales_add] at hs
  have ht := numer_map a b s (coeff_eval x) hscale hs
  have hn' := hc.2
  rw [ht] at hn'
  refine ⟨c l,j,?_⟩
  change Direction (Surface.initial a C b) s u v
  unfold Direction
  dsimp only
  rw [Surface.det_iff,Surface.initial,Surface.update_eq h₁,zero_add,Surface.det_iff]
  change _ ∧ _ ∧ minor ((Surface.point a C (res C (scales (spike l u))) b).update k v).lhs
    ((Surface.point a C (res C (scales (spike l u))) b).update k v).mid
    ((Surface.point a C (res C (scales (spike l u))) b).update k v).rhs s ≠ 0
  rw [Surface.update_point (of_regular h₂)]
  exact ⟨hr,h₂,(mul_ne_zero_iff.mp hn').2⟩

end Rank2.Internal.Sack
