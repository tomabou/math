import FastLDMI.Ports.Parity

/-!
# Adding an alternating interaction to the momentum coordinates
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Polar
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A B : Matrix V V K} {q s : V → ℤ} {x : H V → K} {J : Finset V}

abbrev pos (x : H V → K) : V → K := x ∘ inl
abbrev mom (x : H V → K) : V → K := x ∘ inr

omit [DecidableEq V] [Fintype V] in
theorem pos_mom {x y : H V → K} (a : pos x = pos y) (b : mom x = mom y) : x = y := by
  ext u; cases u with
  | inl j => exact congrFun a j
  | inr j => exact congrFun b j

omit [Fintype V] in
theorem mom_eq (x : H V → K) : top ∅ x = mom x := by ext; simp [top,spot,mom]

omit [Fintype V] in
theorem pos_eq (x : H V → K) : bot ∅ x = pos x := by ext; simp [bot,spot,other,pos]

theorem coord_on :
    On (graph J 0) x ↔ Supp J (pos x) ∧ ∀ j ∈ J, mom x j = 0 := by
  rw [graph_on,zero_mulVec]
  constructor
  · intro e
    constructor
    · intro j n
      simpa [bot,other,spot,n,pos] using congrFun e j
    · intro j n
      simpa [bot,other,spot,n,mom] using congrFun e j
  · intro e
    ext j
    by_cases y : j ∈ J
    · simpa [bot,other,spot,y,mom] using e.2 j y
    · simpa [bot,other,spot,y,pos] using e.1 j y

def slide (B : Matrix V V K) : Change V K := fromBlocks 1 0 B 1

theorem slide_mv (B : Matrix V V K) (x : H V → K) :
    slide B *ᵥ x = Sum.elim (pos x) (B *ᵥ pos x + mom x) := by
  simp [slide,fromBlocks_mulVec,pos,mom]

theorem slide_mul (A B : Matrix V V K) : slide A * slide B = slide (A+B) := by
  simp [slide,fromBlocks_multiply]

omit [Fintype V] in
@[simp] theorem slide_zero : slide (0 : Matrix V V K) = 1 := fromBlocks_one

theorem slide_unit (B : Matrix V V K) : IsUnit (slide B).det := by
  have z : slide B * slide (-B) = 1 := by rw [slide_mul,add_neg_cancel,slide_zero]
  apply isUnit_of_mul_eq_one _ (b := (slide (-B)).det)
  rw [← det_mul,z,det_one]

theorem slide_inv (B : Matrix V V K) : (slide B)⁻¹ = slide (-B) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [slide_mul,add_neg_cancel,slide_zero]

theorem slide_iso (a : Alt B) : Iso (slide B) := by
  refine ⟨slide_unit _,fun x => ?_⟩
  rw [slide_mv]
  change pos x ⬝ᵥ (B *ᵥ pos x + mom x) = _
  rw [dotProduct_add,Star.alternating a,zero_add]; rfl

omit [Fintype V] in
theorem slide_filter (q : V → ℤ) (B : Matrix V V K) :
    Respects (price q) (price q) (slide B) ↔ Respects (-q) q B := by
  refine ⟨fun h i j n => @h (.inr i) (.inl j) n,?_⟩
  rintro h (i|i) (j|j) n
  · exact (Respects.one q) n
  · exact (n rfl).elim
  · exact h n
  · exact (Respects.one (-q)) n

theorem slide_preserves (a : Alt B) (f : Respects (-q) q B) :
    Preserves q q (slide B) := ⟨slide_iso a,(slide_filter ..).mpr f⟩

theorem slide_count (a : Alt B) : Preserves (fun _ => 1) (fun _ => 1) (slide B) :=
  slide_preserves a (fun _ _ _ => by simp)

omit [Fintype V] in
theorem lead_slide (q : V → ℤ) (B : Matrix V V K) :
    lead (price q) (price q) (slide B) = slide (tight q B) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg (fun M : Matrix V V K => M i j) (lead_one q)
  · simp [slide,lead_apply]
  · rfl
  · exact congrArg (fun M : Matrix V V K => M i j) (lead_one (-q))

theorem slide_on :
    On (slide B * graph J 0) x ↔
      Supp J (pos x) ∧ ∀ j ∈ J, (B *ᵥ pos x) j = mom x j := by
  constructor
  · rintro ⟨v,rfl⟩
    have t : On (graph J (0 : Matrix V V K)) _ := ⟨v,rfl⟩
    obtain ⟨h,g⟩ := coord_on.mp t
    rw [← mulVec_mulVec,slide_mv]
    exact ⟨h,fun j hj => by
      change _ = (B *ᵥ pos _ + mom (graph J 0 *ᵥ v)) j
      rw [Pi.add_apply,g j hj,add_zero]; rfl⟩
  · rintro ⟨p,r⟩
    let y := Sum.elim (pos x) (mom x - B *ᵥ pos x)
    have t : On (graph J 0) y := coord_on.mpr ⟨p,fun j hj => sub_eq_zero.mpr (r j hj).symm⟩
    have z := t.map (slide B)
    rw [slide_mv,show pos y = pos x from rfl,show mom y = mom x - B *ᵥ pos x from rfl,add_sub_cancel] at z
    exact (show Sum.elim (pos x) (mom x) = x from pos_mom rfl rfl) ▸ z

theorem slide_shows (B : Matrix V V K) (J : Finset V) :
    Shows (slide B * graph J 0) ∅ ↔ Reg B J := by
  have inj : Function.Injective (slide B * graph J 0).mulVec := by
    intro x y e
    rw [← mulVec_mulVec,← mulVec_mulVec] at e
    exact (graph_shows J 0).inject (Matrix.mulVec_injective_iff_isUnit.mpr
      (Matrix.isUnit_iff_isUnit_det _ |>.mpr (slide_unit B)) e)
  constructor
  · intro h v u
    have y : On (slide B * graph J 0) (Sum.elim v 0) :=
      slide_on.mpr ⟨u.1,u.2⟩
    have z := y.erase h (by rw [mom_eq]; rfl)
    exact fun i => congrFun z (inl i)
  · intro r
    refine shows_iff.mpr fun v e => ?_
    rw [mom_eq] at e
    let x := (slide B * graph J 0) *ᵥ v
    obtain ⟨a,b⟩ := slide_on.mp (show On (slide B * graph J 0) x from ⟨v,rfl⟩)
    have y : pos x = 0 := funext (r _ ⟨a,fun i hi => (b i hi).trans (congrFun e i)⟩)
    exact inj ((pos_mom (y := 0) y e).trans (mulVec_zero _).symm)

end FastLDMI.Polar
