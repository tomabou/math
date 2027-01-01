import PfaffianRecognition.Response

/-!
# A common center for a whole system of equations

Both budgets are fixed constants. The first application, through the
bounded-rank algorithm, gives a regular base whenever a perfect matching
exists. The second constructs one common center for every binary query.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian
open BoundedRank BoundedRank.Algorithm
open scoped Classical

structure Plan where
  base : Budget 2
  first : ℕ
  system : Budget 2
  last : ℕ

def Plan.Sound (t : Plan) : Prop :=
  Covers t.base 1 t.first ∧ Covers t.system 2 t.last

theorem plan_exists : ∃ t : Plan, t.Sound := by
  obtain ⟨s,k,a⟩ := cover_exists 2 1
  obtain ⟨t,l,b⟩ := cover_exists 2 2
  exact ⟨⟨s,k,t,l⟩,a,b⟩

def width (t : Plan) (m : ℕ) := limit t.base m 1 + limit t.system m 2 + 1

variable {n m g : ℕ} {F : Type} [Field F] {G : Graph n m} {t : Plan}
  {grid : Fin g → F} {σ : Perm n} {u : Bits m} {x y : Point m F} {L : ℕ}

def basePoint (t : Plan) (G : Graph n m) (grid : Fin g → F) : Point m F :=
  (phase t.base t.first (assemble 2 (input G) grid))^[n] 0

def centerAt (t : Plan) (G : Graph n m) (grid : Fin g → F) (a : Point m F) :
    Point m F := a + WS.saturate t.system t.last grid (core G a)

def center (t : Plan) (G : Graph n m) (grid : Fin g → F) : Point m F :=
  centerAt t G grid (basePoint t G grid)

def test (G : Graph n m) (u : Bits m) (x : Point m F) : Bool :=
  if decide (bad G u x = 0) then false else true

@[simp] lemma test_iff (G : Graph n m) (u : Bits m) (x : Point m F) :
    test G u x = true ↔ bad G u x ≠ 0 := by simp [test]

def search (L : ℕ) (grid : Fin g → F) (G : Graph n m) (x : Point m F) (u : Bits m) :
    Option (Point m F) := WS.findSmall L grid (fun y => test G u (x+y))

theorem search_some (a : search L grid G x u = some y) :
    Small L (WS.grid grid) y ∧ bad G u (x+y) ≠ 0 :=
  ⟨(WS.findSmall_some a).1, (test_iff _ _ _).mp (WS.findSmall_some a).2⟩

def Complete (L : ℕ) (grid : Fin g → F) (G : Graph n m) (x : Point m F) : Prop :=
  ∀ u, search L grid G x u = none ↔ Solves G u

variable [CharP F 2]

theorem search_none_of_solves (h : Simple G) (a : Solves G u) :
    search L grid G x u = none := by
  apply WS.findSmall_none.mpr
  rintro ⟨y,_,p⟩
  exact (test_iff _ _ _).mp p (bad_zero h a _)

variable [Infinite F]

theorem base_regular (cfg : t.Sound) (h : Simple G)
    (large : limit t.base m 1 < (WS.grid grid).card) (p : Perfect G σ) :
    (tutte G (basePoint t G grid)).det ≠ 0 := by
  rw [← rankDet,Fintype.card_fin]
  have w : (tutte G (mask G σ : Point m F)).det ≠ 0 := by rw [det_mask h p]; exact one_ne_zero
  have full := (rankDet _).mpr w
  rw [Fintype.card_fin] at full
  have eq : (tutte G (basePoint t G grid)).rank = target (input G : Input n n m F) :=
    iterate_correct cfg.1 large (valid h) n 0 (Nat.le_add_left _ _)
  rw [eq]
  exact le_antisymm (Matrix.rank_le_width _) (full.ge.trans (atVal_le (input G) (mask G σ)))

omit [Infinite F] in
/-- A regular nonzero witness for the quadratic objective. -/
lemma mask_hit (h : Simple G) {a : Point m F} (r : (tutte G a).det ≠ 0)
    (p : Perfect G σ) (b : residual G σ u ≠ 0) :
    Hit (core G a) (objective G a u) (mask G σ - a) := by
  have s : Reg (core G a) (mask G σ - a) := by
    rw [reg_iff h r,add_sub_cancel,det_mask h p]
    exact one_ne_zero
  rw [hit_iff h r s,add_sub_cancel,bad_mask h p]
  exact (map_ne_zero_iff _ (embed F).injective).mpr b

/-- The same translated grid tests all the equations, even if the set of
perfect matchings is empty. The proof invokes the existing common center theorem. -/
theorem center_complete (cfg : t.Sound) (h : Simple G)
    (big : width t m ≤ (WS.grid grid).card) :
    Complete t.last grid G (center t G grid) := by
  intro u
  refine ⟨?_,search_none_of_solves h⟩
  intro no σ p
  by_contra ne
  unfold width at big
  have r := base_regular cfg h (grid := grid) (by omega) p
  let a := basePoint t G grid
  obtain ⟨_,path⟩ := WS.saturate_ok t.system t.last grid (core G a)
  have hits := path.hits cfg.2 (by omega)
  obtain ⟨y,sm,q⟩ := (hits _ (fits_objective G a u)).mp ⟨_,mask_hit h r p ne⟩
  have b := (hit_iff h r q.1 u).mp q
  apply WS.findSmall_none.mp no
  refine ⟨y,sm,(test_iff _ _ _).mpr ?_⟩
  rwa [center,centerAt,add_assoc]

end Pfaffian
