import Active

/-! # Witness-preserving reductions for inactive blocks
A test supported on T ignores any changes to a or b outside T.
We pad the terminal vectors there when invoking a subroutine on T. -/

open Filter RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank

variable {I F : Type*} [Field F] [DecidableEq I] [Fintype I]

omit [DecidableEq I] in
theorem finite_support (S : I → Prop) : ∃ A : List I, A.Nodup ∧ support A = S := by
  classical
  let U := Finset.univ.filter S
  refine ⟨U.toList,U.nodup_toList,?_⟩
  funext i
  simp [support,U]

theorem expandSpace (v : Space I F) : v = ∑ i, ins i (v i) := by
  funext i
  rw [Finset.sum_apply]
  simp

namespace Net
variable {p q : Net I F} {S T : I → Prop} {x : I → F}

def In (p : Net I F) (i : I) := p.b i ≠ 0
def Out (p : Net I F) (i : I) := p.row i ≠ 0

def Inputs (p : Net I F) (S : I → Prop) := ∀ i, S i → p.In i
def Outputs (p : Net I F) (S : I → Prop) := ∀ i, S i → p.Out i

theorem a_expand (p : Net I F) (v : Space I F) : p.a v = ∑ i, p.row i (v i) := by
  conv_lhs => rw [expandSpace v,map_sum]
  rfl

omit [DecidableEq I] [Fintype I] in
theorem h_zero_input (on : On T x) (miss : ∀ i, T i → ¬ p.In i) : p.h x = 0 := by
  have e : X x p.b = 0 := by
    funext i
    by_cases hi : T i
    · rw [X_apply,not_ne_iff.mp (miss i hi),smul_zero]; rfl
    · simp [on i hi]
  rw [h,R,Module.End.mul_apply,e,map_zero,map_zero]

theorem h_zero_output (on : On T x) (ok : p.OK x)
    (miss : ∀ i, T i → ¬ p.Out i) : p.h x = 0 := by
  rw [h,a_expand]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : T i
  · rw [not_ne_iff.mp (miss i hi)]; rfl
  · rw [R_support ok _ (on i hi),map_zero]

def Padding (p q : Net I F) (T : I → Prop) := q.C = p.C ∧
  ∀ i, T i → (q.b i = p.b i ∧ q.row i = p.row i)

/-- Padding changes neither the denominator nor any regular value. -/
theorem Padding.eqtest (eq : Padding p q T) (z : I → F) (on : On T z) :
    p.ScalarTest z ↔ q.ScalarTest z := by
  have b0 : X z q.b = X z p.b := by
    funext i
    by_cases hi : T i
    · rw [X_apply,X_apply,(eq.2 i hi).1]
    · simp [on i hi]
  have r : q.R z q.b = p.R z p.b := by
    rw [R,Module.End.mul_apply,b0]
    simp only [R,K,D,eq.1,Module.End.mul_apply]
  have reg : q.OK z = p.OK z := by simp only [OK,D,eq.1]
  rw [ScalarTest,ScalarTest,reg]
  by_cases ok : p.OK z
  · have h : q.h z = p.h z := by
      rw [Net.h,Net.h,r,a_expand,a_expand]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : T i
      · rw [(eq.2 i hi).2]
      · rw [R_support ok _ (on i hi),map_zero,map_zero]
    rw [h]
  · simp [ok]

theorem pad (p : Net I F) (T : I → Prop) (inp : p.Inputs T) (out : p.Outputs T) :
    ∃ q : Net I F, q.Active ∧
      p.Padding q T := by
  classical
  let b := fun i => if T i then p.b i else e F
  let a : I → V F →ₗ[F] F := fun i =>
    if T i then p.row i else LinearMap.snd F F F
  let q : Net I F := ⟨p.C,∑ i, a i ∘ₗ pr i,b⟩
  have ar (i : I) : q.row i = a i := by
    apply LinearMap.ext
    intro u
    change (∑ i, a i ∘ₗ pr i) (ins i u) = _
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have act : q.Active := by
    constructor
    · intro i
      change b i ≠ 0
      by_cases hi : T i
      · simpa only [b,if_pos hi] using (show p.b i ≠ 0 from inp i hi)
      · simp [b,hi,e]
    · intro i
      rw [ar]
      by_cases hi : T i
      · simpa only [a,if_pos hi] using (show p.row i ≠ 0 from out i hi)
      · simp only [a,if_neg hi]
        exact fun h => one_ne_zero (LinearMap.congr_fun h (f F))
  refine ⟨q,act,rfl,?_⟩
  intro i hi
  rw [ar]
  exact ⟨if_pos hi,if_pos hi⟩

variable [Infinite F]

set_option maxHeartbeats 700000 in
theorem search_on (p : Net I F) (T : I → Prop) (inp : p.Inputs T) (out : p.Outputs T) :
    ∃ (A : List I) (r q : State I F) (n : Nat), A.Nodup ∧ support A = T ∧
      (∀ x, On T x → (p.ScalarTest x ↔ r.val.ScalarTest x)) ∧
      Walk (Shift A) r q n ∧ n ≤ A.length * (A.length - 1) ∧
      (p.N T ↔ RankTwo.Interaction.Small A q.val.N) := by
  obtain ⟨r,act,eq⟩ := p.pad T inp out
  obtain ⟨A,nd,ha⟩ := finite_support T
  obtain ⟨q,n,path,le,iff⟩ := active_search nd (⟨r,act⟩ : State I F)
  refine ⟨A,⟨r,act⟩,q,n,nd,ha,eq.eqtest,path,le,?_⟩
  rw [← iff,ha]
  constructor
  · rintro ⟨x,on,hx⟩
    exact ⟨x,on,(eq.eqtest x on).mp hx⟩
  · rintro ⟨x,on,hx⟩
    exact ⟨x,on,(eq.eqtest x on).mpr hx⟩

omit [DecidableEq I] in
/-- Split off T and choose its part of a nonzero witness regularly. -/
theorem split_active (n : p.N S) (zero : ¬ p.N T) :
    ∃ z y, On T z ∧ p.OK z ∧ On (fun i => S i ∧ ¬ T i) y ∧ (p.move z).ScalarTest y := by
  have n' : p.N (fun i => T i ∨ (S i ∧ ¬ T i)) := p.N_mono n (by tauto)
  obtain ⟨z,on,⟨y,oy,ok,nz⟩,oz⟩ := Reach.okBoth (p.open_scalar.further _)
    (reach_union.mp n') p
  have oy' := (OK_move oz y).mpr ok
  rw [h_move oz oy',p.vanishes zero on oz,zero_add] at nz
  exact ⟨z,y,on,oz,oy,oy',nz⟩

omit [Fintype I] [Infinite F] [DecidableEq I] in
theorem move_correct (sub : ∀ ⦃i⦄, T i → S i) (zero : ¬ p.N T)
    (on : On T x) (ok : p.OK x) :
    p.N S ↔ (p.move x).N S := by
  have h0 := p.vanishes zero on ok
  constructor
  · rintro ⟨y,oy,py,hy⟩
    have m : x + (y-x) = y := by abel
    have k := (OK_move ok (y-x)).mpr (m.symm ▸ py)
    refine ⟨_,oy.sub (on.mono sub),k,?_⟩
    have e := h_move ok k
    rw [m,h0,zero_add] at e
    rwa [← e]
  · rintro ⟨y,oy,py,hy⟩
    refine ⟨_,(on.mono sub).add oy,(OK_move ok y).mp py,?_⟩
    rwa [h_move ok py,h0,zero_add]

end Net
end SymbolicRank

