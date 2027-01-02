import NR53.WideLabBelow

/-! D.3. Pulling the determinant test through the equal-price block preserves nonvanishing. The pivot is an ordinary coordinate of this test, even if it previously represented the vacuum. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {f g : Dual F (I → F)} {M N : (I → F) ≃ₗ[F] (I → F)}
variable {T : Set I} {z u : I → F} {d₀ : F}

def band (L : Set I) (p s : I → ℤ) (b : I) (v : I → F) :=
  ∀ i, v i ≠ 0 → i ∈ L ∧ p i = p b ∧ s i = s b

def incoming (M : Iso) (p : I → ℤ) (z : I → F) (i : I) :=
  z ⬝ᵥ level M p p (axis F i)

theorem decompose (v : I → F) : v = ∑ i, v i • axis F i := by
  ext i
  exact (embed_at (f:=id) Function.injective_id v i).symm

theorem dot_incoming (M : Iso) (p : I → ℤ) (z v : I → F) :
    z ⬝ᵥ level M p p v = incoming M p z ⬝ᵥ v := by
  conv_lhs => rw [decompose v,map_sum,dotProduct_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,dotProduct_smul,smul_eq_mul,mul_comm]
  rfl

theorem Compact.in_nonzero (r : Compact L T p s a b M Z G) (nz : z ≠ 0) :
    incoming M (switch a p) z ≠ 0 := by
  intro v
  apply nz
  ext i
  obtain ⟨x,e⟩ := r.level_unit.2 (axis F i)
  have y := dot_incoming M (switch a p) z x
  rw [e,v,zero_dotProduct] at y
  simpa [axis] using y

theorem Compact.in_band (r : Compact L T p s a b M Z G)
    (m : band L (switch a p) (switch a s) b z) :
    band L (switch a p) (switch a s) b (incoming M (switch a p) z) := by
  intro i h
  obtain ⟨j,_,d⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y,w,k⟩ := m j (left_ne_zero_of_mul d)
  have e := right_ne_zero_of_mul d
  rw [r.level_entry i j] at e
  split at e
  next q =>
    refine ⟨?_,q.1.symm.trans w,q.2.symm.trans k⟩
    by_contra u
    have n : j ≠ i := fun d => u (d ▸ y)
    rw [r.locality i u] at e
    simp [axis,n] at e
  contradiction

theorem Compact.out_band (r : Compact L T p s a b M Z G)
    (m : band L (switch a p) (switch a s) b v) :
    band L (switch a p) (switch a s) b (level M (switch a p) (switch a p) v) := by
  intro j h
  rw [decompose v,map_sum,Finset.sum_apply] at h
  obtain ⟨i,_,d⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [map_smul,Pi.smul_apply,smul_eq_mul] at d
  obtain ⟨y,w,k⟩ := m i (left_ne_zero_of_mul d)
  have e := right_ne_zero_of_mul d
  rw [r.level_entry i j] at e
  split at e
  next q =>
    refine ⟨?_,q.1.trans w,q.2.trans k⟩
    by_contra u
    have n : j ≠ i := fun d => u (d.symm ▸ y)
    rw [r.sparse j (fun z => u (r.marks z))] at e
    simp [axis,n] at e
  contradiction

theorem Compact.query (r : Compact L T p s a b M Z G) (l : ℤ)
    (m : band L (switch a p) (switch a s) b z) (nz : z ≠ 0)
    (e : incoming M (switch a p) z a = 0) :
    Recover.Query (stretch p a l) s a L (switch a p b-l) (switch a s b)
      (incoming M (switch a p) z) := by
  refine ⟨r.in_nonzero nz,?_⟩
  intro i h
  have k : i ≠ a := fun t => h (t.symm ▸ e)
  obtain ⟨u,v,w⟩ := r.in_band m i h
  simp only [switch,ite_eq_right k] at v w
  exact ⟨u,k,by simp only [stretch,ite_eq_right k.symm,sub_left_inj];exact v,w⟩

/-! D.3. Send a real normalized response through the stored same-price map. The pivot component and the two-axis component retain a common scalar. -/
def carried (a : I) (d : F) (v : I → F) := d • axis F a + v

theorem carry_clear (e : v a = 0) (d : F) :
    flip F a (gen F (carried a d v)) = Recover.blade a d v := by
  have t : carried a d v a = d := by simp [carried,axis,e]
  rw [unpack,t,carried,map_add,map_smul,mul_add,basisElt,mul_smul_comm,gen_self,
    smul_zero,zero_add]
  rfl

theorem Compact.pass_blade (r : Compact L T p s a b M Z G)
    (v : I → F) (d : F) (e : v a = 0) :
    let u := level M (switch a p) (switch a p) (carried a d v)
    G (Recover.blade a d v) = Recover.blade b (u b) u := by
  have t := LinearMap.congr_fun r.leading (Recover.blade a d v)
  change G _ = flip F b (push _ (flip F a (Recover.blade a d v))) at t
  rw [t,← carry_clear e d,flip_twice,push_gen,unpack]
  rfl

theorem carry_band (g : Recover.Graded P (stretch p a l) s a L (switch a p b-l)
    (switch a s b) d₀ v) (h : a ∈ L) :
    band L (switch a p) (switch a s) b (carried a d₀ v) := by
  intro i m
  have t : v a = 0 := by by_contra n; exact (g.support a n).2.1 rfl
  by_cases e : i = a
  · subst i
    have u := g.zero (by simpa [carried,axis,t] using m)
    simp only [stretch,switch,ite_true] at u
    exact ⟨h,by simp only [switch,ite_true];omega,by simp only [switch,ite_true];omega⟩
  obtain ⟨u,_,w,j⟩ := g.support i (by simpa [carried,axis,e] using m)
  simp only [stretch,ite_eq_right (Ne.symm e)] at w
  simp only [switch,ite_eq_right e] at w j ⊢
  exact ⟨u,by omega,j⟩

def Delivered (P : FamilyOut F I) (b : I) (v : I → F) :=
  ∃ x, ∃ c : F, c ≠ 0 ∧ P 0 0 x (c • Recover.blade b (v b) v)

theorem Compact.offer (r : Compact L T p s a b M Z G)
    (g : Recover.Graded P (stretch p a l) s a L (switch a p b-l)
      (switch a s b) d₀ v) :
    let u := level M (switch a p) (switch a p) (carried a d₀ v)
    band L (switch a p) (switch a s) b u ∧ Delivered (send P p s a b (bundle a b M Z) G) b u := by
  refine ⟨r.out_band (carry_band g r.held.initial),?_⟩
  obtain ⟨x,c,n,y⟩ := g.actual
  have t : v a = 0 := by by_contra m; exact (g.support a m).2.1 rfl
  refine ⟨bundle a b M Z x,c,n,x,c • Recover.blade a d₀ v,?_,rfl,?_⟩
  · have m : stretch p a l a + (switch a p b - l) = 0 + gap a b p := by
      rw [stretch,ite_eq_left rfl,gap];ring
    rw [m] at y
    rw [zero_add (gap a b s)];exact y
  rw [map_smul,r.pass_blade v d₀ t]

/-! D.3. The entrance coefficient decides whether a real query is needed. -/
theorem Compact.empty_offer (r : Compact L T p s a b M Z G) (l : ℤ)
    (m : band L (switch a p) (switch a s) b z) (empty : P 0 0 1 1)
    (e : incoming M (switch a p) z a ≠ 0) :
    let u := level M (switch a p) (switch a p) (axis F a)
    band L (switch a p) (switch a s) b u ∧
      Delivered (send P p s a b (bundle a b M Z) G) b u ∧ z ⬝ᵥ u ≠ 0 := by
  obtain ⟨_,u,v⟩ := r.in_band m a e
  have k : stretch p a l a + (switch a p b-l) = 0 ∧ s a + switch a s b = 0 := by
    rw [← u,← v,stretch,ite_eq_left rfl]
    simp [switch]
  have g : Recover.Graded P (stretch p a l) s a L (switch a p b-l)
      (switch a s b) 1 0 := by
    refine ⟨⟨1,1,one_ne_zero,?_⟩,fun _ h => False.elim (h rfl),fun _ => k⟩
    simpa [Recover.blade,k.1,k.2] using empty
  have y := r.offer g
  simp only [carried,one_smul,add_zero] at y
  exact ⟨y.1,y.2,e⟩

theorem Compact.picked_offer (r : Compact L T p s a b M Z G)
    (e : incoming M (switch a p) z a = 0)
    (g : Recover.Graded P (stretch p a l) s a L (switch a p b-l)
      (switch a s b) d₀ v)
    (k : incoming M (switch a p) z ⬝ᵥ v = 1) :
    let u := level M (switch a p) (switch a p) (carried a d₀ v)
    band L (switch a p) (switch a s) b u ∧
      Delivered (send P p s a b (bundle a b M Z) G) b u ∧ z ⬝ᵥ u ≠ 0 := by
  have y := r.offer g
  refine ⟨y.1,y.2,?_⟩
  rw [dot_incoming,carried,dotProduct_add,dotProduct_smul,k]
  simp [axis,e]

end NR53.Wedge.Spin.Deferred
