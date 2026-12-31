import Rank2.Forest.PrimalEigen
import Rank2.Forest.PrimalMode

/-! Descent of the index certificate and the ground-field encoding of
a successful run. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Matrix Extension Pencil Code Run

variable {n p m k : ℕ} {K L : Type} [Field K] [Field L]
    {f : K →+* L} {a : Data n p m K} {y : Report n p m} {x : Fin m → K}

theorem nonzero_minor {s : Support m} {r : ℕ}
    {I : Fin r → Fin n} {J : Fin r → Fin p} :
    minor (extend f a) s I J ≠ 0 ↔ minor a s I J ≠ 0 := by
  unfold minor
  rw [symbolic_extend,Matrix.submatrix_map]
  change ((MvPolynomial.map f).mapMatrix ((symbolic a s).submatrix I J)).det ≠ 0 ↔ _
  rw [← RingHom.map_det]
  exact (MvPolynomial.map_injective f f.injective).ne_iff' (map_zero _)

theorem recorded_extend {full : Bool} : Indices full (extend f a) y ↔ Indices full a y := by
  simp only [Indices,Kept,Optimal,rank_extend,nonzero_minor]

theorem at_extend (f : K →+* L) (a : Data n p m K) (x : Fin m → K) :
    atPoint (extend f a) (Support.all m) (f ∘ x) =
      (atPoint a (Support.all m) x).map f := by
  ext i j
  simp [atPoint,extend,entry,Support.all]

theorem Realization.ascend {full : Bool} (h : Realization full a y x) (f : K →+* L) :
    Realization full (extend f a) y (f ∘ x) := by
  obtain ⟨hr,hn,hs,I,J,hI,hJ,hd⟩ := h
  refine ⟨recorded_extend.mpr hr,?_,?_,I,J,hI,hJ,?_⟩
  · rw [numeric,at_extend,rank_map]; exact hn
  · intro i
    simp [hs i]
  · rw [at_extend,Matrix.submatrix_map]
    change (f.mapMatrix ((atPoint a (Support.all m) x).submatrix I J)).det ≠ 0
    rw [← RingHom.map_det]
    exact fun e => hd (f.injective (e.trans (map_zero _).symm))

def law (full : Bool) : ResultLaw where
  recorded := Indices full
  realizes := Realization full
  record h := h.1
  descend := recorded_extend.mp
  ascend h f := h.ascend f

def cells (k : ℕ) (x : Fin m → K) : Pack m k K :=
  ((1 : Sq (Fin k) K), fun i => Matrix.scalar (Fin k) (x i))

theorem identity_valid {R : ResultLaw} (h : R.realizes a y x) (hk : 0 < k) :
    R.Valid a (k := k) (y,cells k x) := by
  refine ⟨R.record h,fun L _ _ f => ?_,fun _ j => ?_⟩
  · let U := (1 : Sq (Fin k) L)
    have hU : IsUnit U.det := by simp [U]
    let s := splitting f U hU
    let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    have hs : Represents s (cells k x) (fun _ => f ∘ x) :=
      ⟨s.valid_one,fun j _ i => split_ground f U hU (x i) j⟩
    refine ⟨hs.exists_decode,fun x' hx' => ?_⟩
    obtain ⟨j,_,rfl⟩ := hs.coordinate hx'
    exact R.ascend h f
  · have he : (fun i => (cells k x).2 i j j) = x := by
      funext i
      simp [cells,Matrix.scalar_apply]
    exact he.symm ▸ h

abbrev Compose (d n p m k : ℕ) := Code (Both (Point d) (Data n p m)) (Solution n p m k)
abbrev Source (n p m : ℕ) := Both (Record n p m) (Point m)

def direct (n p m k : ℕ) : Code (Source n p m) (Solution n p m k) :=
  .pair .fst (.pair (numeral (Fin k) true) (.tab fun i => ground (Fin k) (.atIdx .snd i)))

def directW (m k : ℕ) := cellW k + m * (cellW k + 2)

theorem direct_ok [DecidableEq K] (g : Gauge K) (y : Report n p m)
    (x : Fin m → K) (k : ℕ) :
    Meets ((direct n p m k).run (height g) (y,x)) (y,cells k x) (directW m k) 2 := by
  let b : Source n p m K := (y,x)
  have hh (e : Bool) : height g (if e then 1 else 0) ≤ 2 := by
    cases e
    · exact height_zero g
    · exact (Fits.one g (d := 1) (b := 0) one_ne_zero (ValidScale.one _)).height_le
  have he : cellW k = Code.matCost (Fintype.card (Fin k)) (Fintype.card (Fin k)) 4 := by
    rw [Fintype.card_fin]; rfl
  have hE : Meets ((numeral (Fin k) true : Code (Source n p m) _).run (height g) b)
      (1 : Sq (Fin k) K) (cellW k) 2 := by
    rw [he]
    refine Code.tab_meets fun i => Code.tab_meets fun j => ?_
    by_cases e : i = j
    · subst j
      simp only [Matrix.one_apply_eq,decide_true,Bool.and_true]
      exact ⟨rfl,by change 1 ≤ 4;decide,hh true⟩
    · rw [Matrix.one_apply_ne e]
      simp only [e,decide_false,Bool.and_false]
      exact ⟨rfl,by change 1 ≤ 4;decide,hh false⟩
  have hX (i : Fin m) :
      Meets ((ground (Fin k) (.atIdx .snd i) : Code (Source n p m) _).run (height g) b)
        (Matrix.scalar (Fin k) (x i)) (cellW k) 2 := by
    rw [he]
    refine Code.tab_meets fun j => Code.tab_meets fun l => ?_
    by_cases e : j = l
    · subst l
      simp only [Matrix.scalar_apply,Matrix.diagonal_apply_eq]
      exact ⟨rfl,by change 2 ≤ 4;decide,Nat.zero_le _⟩
    · simp only [e,↓reduceIte,Matrix.scalar_apply,Matrix.diagonal_apply_ne _ e]
      exact ⟨rfl,by change 1 ≤ 4;decide,hh false⟩
  have hy : Meets ((.fst : Code (Source n p m) _).run (height g) b) y 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hu := Code.tab_meets hX
  rw [Fintype.card_fin] at hu
  exact (pair_meets hy (pair_meets hE hu)).weaken (by unfold directW;omega) (by omega)

end Rank2.Primal

