import Rank2.Large.Outside

/-! Exactness and provenance of the compact right-hand side, before
and after basis selection. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Submodule Transfer
variable {m a : ℕ} {K J I T U : Type} [Field K] [Fintype I] [Fintype J] [Fintype T] [Fintype U]
  {G : Finset (Fin m)} {C Z P M : Matrix (Line m) (Line m) K}
  {R : Matrix (Line m) J K} {L : Matrix I (Line m) K} {p : Zones (Fin m)}
  {V W : Submodule K (Line m → K)}
  {F Y : Finset (Line m)}
  {X : Matrix (Line G.card) T K} {t : T → Option (Fin m)}

theorem Sourced.take (h : Sourced p G C R Z X t) {f : U → T}
    (he : (X.submatrix id f).mulVecLin.range = X.mulVecLin.range) :
    Sourced p G C R Z (X.submatrix id f) (t ∘ f) :=
  ⟨he.trans h.spans,fun i => h.head (f i),fun i => h.edge (f i)⟩

theorem Sourced.initial
    (hr : X.mulVecLin.range = (axis K G * R).mulVecLin.range) :
    Sourced p G C R 0 X (fun _ => none) := by
  constructor
  · rw [supply,Matrix.mul_fromCols,Matrix.mul_zero,Matrix.mul_zero,ranges_cols,
      Matrix.mulVecLin_zero,LinearMap.range_zero,sup_bot_eq,hr]
  · exact fun k _ => hr.le (cols_range k)
  · simp

def sources (T : Type) (Y : Finset (Line m)) : T ⊕ Y → Option (Fin m)
  | .inl _ => none
  | .inr j => some j.1.1

theorem Sourced.join (hp : Chart P F V) (hv : Divided p V) (h : p.Valid a)
    (hg : Closed p G) (hz : ann Z = V) (hpr : Prior p C R Z)
    (hm : Chart M Y W) (hw : V ≤ W) (hc : Rows (exterior G C) W)
    (hr : X.mulVecLin.range = (axis K G * R).mulVecLin.range) :
    Sourced p G C R Z (fromCols X (exterior G C * pick Pᵀ (Y \ F))) (sources T (Y \ F)) := by
  constructor
  · rw [supply,Matrix.mul_fromCols,ranges_cols,ranges_cols,hr,exterior_span hp hz hm hw hc,
      exterior,Matrix.mul_assoc]
  · rintro (i|i) hi
    · exact hr.le (cols_range i)
    · contradiction
  · rintro (i|i) j hi
    · contradiction
    · obtain rfl : i.1.1 = j := Option.some.inj hi
      exact exterior_off hp hv h hg hz hpr i.val

theorem Sourced.test (h : Sourced p G C R Z X t)
    {Y : Matrix (Line G.card) (Line G.card) K}
    (ht : Reach.TestMatrix (localM G C) X Y) :
    Reach.TestMatrix (localM G C) (axis K G * supply G C R Z) Y :=
  test_transfer ht h.spans

variable [DecidableEq I] [DecidableEq J]
  {B D : Finset (Line m)} {A : Matrix (Line m) (Line m) K}

omit [Fintype J] [DecidableEq J] in
theorem Rows.compact {V' : Submodule K (J → K)} (hc : Rows (axes K B * R) V') (hg : coords G ⊆ B) :
    Rows (axis K G * R) V' := by
  rw [axis_mul]
  rw [axes_mul] at hc
  exact Rows.of_entry fun i => hc.entry ⟨label G i,hg ((in_coords ..).mpr (label_mem G i))⟩

theorem registry_exterior (hx : Supported D A) (hg : coords G ⊆ B)
    (L : Matrix I (Line m) K) (C : Matrix (Line m) (Line m) K) (R : Matrix (Line m) J K)
    (Y : Finset I) (Q : Finset J) (q : Matrix Q Y K)
    (V : Submodule K (Line m → K)) :
    Rows (exterior G (inner C A L R (raise Y Q q))) (registry C L B D Y V) := by
  obtain ⟨h₁,h₂,h₃⟩ := raw_rows C L B D Y V
  have hc := Rows.from_space h₁
  have ht := Rows.inner_diff hx (hc.restrict subset_union_right) (Rows.from_space h₂) R Q q
  apply exterior_rows
  · have hh := (ht.mul (axis K G)).add (hc.compact (hg.trans subset_union_left))
    rwa [Matrix.mul_sub,sub_add_cancel] at hh
  · have hu : Rows (axes K B) (registry C L B D Y V) := Rows.unit_iff.mpr h₃
    rw [← Matrix.mul_one (axes K B)] at hu
    simpa using hu.compact hg

theorem right_sources {N : Matrix J J K} {Q J₀ : Finset J}
    (hn : Chart N Q (space Rᵀ D)) (hs : Seen J₀ (space Rᵀ (B ∪ D)))
    (hg : coords G ⊆ B) :
    (pick (axis K G * (R*Nᵀ)) J₀).mulVecLin.range =
      (axis K G * (R*Nᵀ)).mulVecLin.range := by
  rw [← Matrix.mul_assoc]
  apply Seen.pick_range
  apply hn.residual_seen (space_mono _ subset_union_right) hs
  exact (Rows.from_space (le_refl (space Rᵀ (B ∪ D)))).compact (hg.trans subset_union_left)

end Rank2.Large
