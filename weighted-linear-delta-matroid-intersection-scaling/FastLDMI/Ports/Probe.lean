import FastLDMI.Ports.Fan

/-!
# The two probes as a scalar kernel system

An opposite plane imposes the two homogeneous probe equations while
keeping two independent momentum coefficients.
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {h : V} {f r : V → K} {x : H V → K} {P R : Rep V K}
  {B : Matrix V V K} {J : Finset V}

def fuse (h : V) (f : V → K) (B : Matrix V V K) :=
  basis (fan h f) * slide B

theorem fuse_count (n : f h = 1) (a : Alt B) :
    Preserves (fun _ => 1) (fun _ => 1) (fuse h f B) :=
  (basis_count (fan_unit n)).mul (slide_count a)

theorem fuse_price {q : V → ℤ} (n : Ready q h f) (a : Alt B) (u : Respects (-q) q B) :
    Preserves q q (fuse h f B) := n.compatible.preserves.mul (slide_preserves a u)

theorem fuse_lead {q : V → ℤ} (n : Ready q h f) (a : Alt B) (u : Respects (-q) q B) :
    lead (price q) (price q) (fuse h f B) = fuse h (exactRow q h f) (tight q B) := by
  rw [fuse,n.compatible.preserves.filtered.lead_mul (slide_preserves a u).filtered,
    n.compatible.lead_basis,lead_fan,lead_slide]; rfl

theorem fan_dot (d : r h = 0) (f z : V → K) :
    r ⬝ᵥ fan h f *ᵥ z = r ⬝ᵥ z := by
  refine sum_congr rfl fun j _ => ?_
  by_cases a : j = h
  · subst j; simp [d]
  rw [fan_mv,if_neg a]

theorem fan_fix (d : r h = 0) (f : V → K) : (fan h f)ᵀ *ᵥ r = r := by
  ext i
  rw [← Star.dot_unit i ((fan h f)ᵀ *ᵥ r),mulVec_transpose,← dotProduct_mulVec,
    fan_dot d,Star.dot_unit]

theorem Y_eq (d : r h = 0) :
    (∃ t : K, Y h x = t • r) ↔ pos x h = 0 ∧
        ∃ a b : K, mom x = a • Star.unitVec K h + b • r := by
  constructor
  · rintro ⟨b,g⟩
    refine ⟨by simpa [pos,Y,flat,bot,spot,other,d] using congrFun g h, mom x h,b,?_⟩
    ext i
    by_cases n : i = h
    · subst i; simp [Star.unitVec,d]
    · simpa [mom,Y,flat,bot,spot,other,n,Ne.symm n,Star.delta] using congrFun g i
  · rintro ⟨u,a,b,w⟩
    refine ⟨b,?_⟩
    ext i
    by_cases n : i = h
    · subst i; simpa [pos,Y,flat,bot,spot,other,d] using u
    · simpa [mom,Y,flat,bot,spot,other,n,Ne.symm n,Star.delta] using congrFun w i

theorem undo_fan (n : f h = 1) (d : r h = 0) (x : V → K) (a b : K) :
    ((fan h f)⁻¹)ᵀ *ᵥ x = a • Star.unitVec K h + b • r ↔
      x = a • f + b • r := by
  have i : Function.Injective (fan h f)ᵀ.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det _ |>.mpr
      (by rw [det_transpose]; exact fan_unit n))
  rw [← i.eq_iff,mulVec_mulVec,← transpose_mul,nonsing_inv_mul _ (fan_unit n),transpose_one,
      one_mulVec,mulVec_add,mulVec_smul,mulVec_smul,fan_row,fan_fix d]

theorem probe_on (o : Opposite h r R) (n : f h = 1) (d : r h = 0) :
    On R (basis (fan h f) *ᵥ x) ↔
      (f ⬝ᵥ pos x = 0 ∧ r ⬝ᵥ pos x = 0) ∧ ∃ a b : K, mom x = a • f + b • r := by
  rw [o.criterion,Y_eq d,fan_X d,basis_mv]
  change ((fan h f *ᵥ pos x) h = 0 ∧ ∃ a b : K,
    ((fan h f)⁻¹)ᵀ *ᵥ mom x = a • Star.unitVec K h + b • r) ∧ _ ↔ _
  simp only [fan_mv,undo_fan n d]
  tauto

theorem apart_image {A : Change V K} (u : Iso A) (P R : Rep V K) :
    Apart (A * P) R ↔ ∀ x, On P x → On R (A *ᵥ x) → x = 0 := by
  constructor
  · intro h x t e
    have i := Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det _ |>.mpr u.unit)
    exact i ((h _ (t.map _) e).trans (mulVec_zero _).symm)
  · rintro g _ ⟨x,rfl⟩ t
    rw [← mulVec_mulVec] at t ⊢
    rw [g _ ⟨x,rfl⟩ t,mulVec_zero]

def KernelTest (B : Matrix V V K) (J : Finset V) (f r : V → K) :=
  ∀ (z : V → K) (a b : K), Supp J z → f ⬝ᵥ z = 0 → r ⬝ᵥ z = 0 →
    (∀ j ∈ J, (B *ᵥ z) j = (a • f + b • r) j) → z = 0 ∧ a = 0 ∧ b = 0

theorem probe_test (alt : Alt B) (p : J.card % 2 = 0)
    (n : f h = 1) (d : r h = 0) (u : r ≠ 0) :
    Tests (fuse h f B * graph J 0) h r ↔ KernelTest B J f r := by
  obtain ⟨R,o⟩ := opposite_exists h r u
  have e := (fuse_count n alt).even (coord_plane J) ((graph_shows ..).even (coord_plane J) p)
  rw [o.test ((fuse_count n alt).toIso.map (coord_plane _)) e,fuse,Matrix.mul_assoc,
    apart_image (basis_iso (fan_unit n))]
  constructor
  · intro g z a b v w y k
    let x := Sum.elim z (a • f + b • r)
    have xz : x = 0 := g x (slide_on.mpr ⟨v,k⟩)
      ((probe_on o n d).mpr ⟨⟨w,y⟩,a,b,rfl⟩)
    have yz : a • f + b • r = 0 := congrArg mom xz
    have az : a = 0 := by simpa [n,d] using congrFun yz h
    rw [az,zero_smul,zero_add] at yz
    exact ⟨congrArg pos xz,az,(smul_eq_zero.mp yz).resolve_right u⟩
  · intro g x m y
    obtain ⟨v,k⟩ := slide_on.mp m
    obtain ⟨⟨w,z⟩,a,b,fm⟩ := (probe_on o n d).mp y
    rw [fm] at k
    obtain ⟨j,rfl,rfl⟩ := g _ _ _ v w z k
    exact pos_mom j (by rw [fm,zero_smul,zero_smul,add_zero]; rfl)

end
end FastLDMI.Polar
