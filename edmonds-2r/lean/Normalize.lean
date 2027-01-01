import Equiv

/-! # Removing scalar diagonal blocks and normalizing a finite subsystem -/

open Filter RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank

variable {I F : Type*} [Field F]

def avoids (d x : I → F) := ∀ i, 1 + d i * x i ≠ 0

theorem avoids_open [Fintype I] (d : I → F) : OpenLine (avoids d) := by
  intro z w c h
  apply eventually_all.mpr
  intro i
  exact ((RAt.scalar 1).add ((RAt.scalar (d i)).mul
    ((RAt.scalar (z i)).add (RAt.param.mul (RAt.scalar (w i)))))).nz (h i)

def param (d x : I → F) := fun i => x i / (1 + d i * x i)

theorem On.param {S : I → Prop} {x : I → F} (h : On S x) (d : I → F) :
    On S (SymbolicRank.param d x) := by
  intro i hi
  simp [SymbolicRank.param,h i hi]

theorem X_ins [DecidableEq I] (x : I → F) (i : I) (v : V F) :
    X x (ins i v) = ins i (x i • v) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

namespace Net
variable {p : Net I F} {d x : I → F} {i j : I}

def offset (p : Net I F) (d : I → F) := {p with C := p.C + X d}

theorem undo_offset (p : Net I F) (d : I → F) : (p.offset d).offset (-d) = p := by
  simp [offset,add_assoc,← X_add]

theorem offset_D (p : Net I F) (av : avoids d x) (v : Space I F) (i : I) :
    p.D x v i = (1 + d i * x i) • (p.offset d).D (param d x) v i := by
  simp only [D,offset,LinearMap.sub_apply,LinearMap.add_apply,Module.End.one_apply,
    Module.End.mul_apply,Pi.sub_apply,Pi.add_apply,X_apply,param,smul_sub,smul_smul,
    mul_div_cancel₀ _ (av i)]
  module

theorem offset_OK [Fintype I] (op : p.OK x) (av : avoids d x) :
    (p.offset d).OK (param d x) := by
  rw [OK,LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot'] at op ⊢
  intro v hv
  apply op
  funext i
  rw [offset_D p av,hv]
  simp

theorem offset_R [Fintype I] (op : p.OK x) (av : avoids d x) :
    (p.offset d).R (param d x) = p.R x := by
  apply LinearMap.ext
  intro u
  have h := LinearMap.congr_fun (DR (offset_OK op av)) u
  rw [Module.End.mul_apply] at h
  have e : p.D x ((p.offset d).R (param d x) u) = X x u := by
    funext i
    rw [offset_D p av,h,X_apply,X_apply,smul_smul,param,mul_div_cancel₀ _ (av i)]
  change _ = p.K x (X x u)
  rw [← e,← Module.End.mul_apply,KD op]
  rfl

theorem R_support (op : p.OK x) (u : Space I F) (hi : x i = 0) :
    p.R x u i = 0 := by
  rw [R_solve op, X_apply,hi,zero_smul]

theorem K_support (op : p.OK x) (u : Space I F) (hi : x i = 0) :
    p.K x u i = u i := by
  rw [K_eq op, LinearMap.add_apply, Pi.add_apply, Module.End.one_apply,
    Module.End.mul_apply, R_support op _ hi, add_zero]

theorem offset_b [Fintype I] (op : p.OK x) (av : avoids d x) (hi : x i = 0) :
    ((p.offset d).move (param d x)).b i = (p.move x).b i := by
  change p.b i + (p.C + X d) ((p.offset d).R (param d x) p.b) i = _
  rw [offset_R op av,LinearMap.add_apply,Pi.add_apply,X_apply,R_support op _ hi,
    smul_zero,add_zero]
  rfl

variable [DecidableEq I]

theorem offset_K [Fintype I] (op : p.OK x) (av : avoids d x) (hi : x i = 0) (u : V F) :
    (p.offset d).K (param d x) (ins i u) = p.K x (ins i u) := by
  rw [K_eq (offset_OK op av),offset_R op av,K_eq op,
    LinearMap.add_apply, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply]
  change _ + p.R x ((p.C + X d) (ins i u)) = _
  have e : p.R x (X d (ins i u)) = 0 := by
    rw [R, Module.End.mul_apply,X_ins,X_ins,hi,zero_smul,map_zero,map_zero]
  rw [LinearMap.add_apply,map_add,e,add_zero]

theorem offset_H [Fintype I] (op : p.OK x) (av : avoids d x)
    (hi : x i = 0) (hj : x j = 0) (ne : i ≠ j) :
    ((p.offset d).move (param d x)).H i j = (p.move x).H i j := by
  have erow (v : V F) : ((p.offset d).move (param d x)).row i v = (p.move x).row i v := by
    change p.a ((p.offset d).K (param d x) (ins i v)) = _
    rw [offset_K op av hi]
    rfl
  have eblock (v : V F) : ((p.offset d).move (param d x)).block i j v =
      (p.move x).block i j v := by
    change (p.C + X d) ((p.offset d).K (param d x) (ins j v)) i = _
    rw [offset_K op av hj,LinearMap.add_apply,Pi.add_apply,X_apply,K_support op _ hi,
      ins_apply,if_neg ne,smul_zero,add_zero]
    rfl
  rw [H,erow,offset_b op av hj,eblock]
  rfl

variable [Fintype I] [Infinite F] {S W : I → Prop}

omit [DecidableEq I] in
theorem offset_N (d : I → F) (h : p.N S) : (p.offset d).N S := by
  have aux : Reach S (avoids d) := ⟨0, On.zero _, by simp [avoids]⟩
  obtain ⟨x,hx,⟨op,hn⟩,av⟩ := reach_and p.open_scalar (avoids_open d) h aux
  refine ⟨_,hx.param d,offset_OK op av,?_⟩
  rw [Net.h,offset_R op av]
  exact hn

theorem offset_E (d : I → F) (ni : ¬ W i) (nj : ¬ W j) (ne : i ≠ j)
    (h : p.E W i j) : (p.offset d).E W i j := by
  have aux : Reach W (avoids d) := ⟨0, On.zero _, by simp [avoids]⟩
  obtain ⟨x,hx,⟨op,hn⟩,av⟩ := reach_and (p.open_edge i j) (avoids_open d) h aux
  refine ⟨_,hx.param d,offset_OK op av,?_⟩
  rwa [offset_H op av (hx i ni) (hx j nj) ne]

theorem offset_same (p : Net I F) (d : I → F) : Same p (p.offset d) where
  scalar S := ⟨offset_N d, fun h => by simpa only [undo_offset] using offset_N (-d) h⟩
  edge := by
    intro _ W i j _ _ _ _ ni nj ne
    exact ⟨offset_E d ni nj ne,fun h => by
      simpa only [undo_offset] using offset_E (-d) ni nj ne h⟩

/-- The only scalar hypotheses in the frame construction concern singletons. -/
def Singles (p : Net I F) (S : I → Prop) : Prop :=
  ∀ i, S i → ¬ p.N (fun k => k = i)

omit [Infinite F] [Fintype I] [DecidableEq I] in
theorem Singles.of_zero (zero : ¬ p.N S) : p.Singles S := by
  intro i hi h
  exact zero (p.N_mono h (by rintro _ rfl; exact hi))

omit [Infinite F] [Fintype I] in
theorem Same.singles {q : Net I F} (eq : Same p q) (h : p.Singles S) : q.Singles S :=
  fun i hi hq => h i hi ((eq.scalar _).mpr hq)

def Aligned (p : Net I F) (S : I → Prop) : Prop :=
  ∀ i, S i → p.b i = e F ∧ ∀ v, p.row i v = v.2

theorem align_all (ha : p.Active) (h : p.Singles S) :
    ∃ q : Net I F, Same p q ∧ q.Aligned S := by
  classical
  have ex (i : I) : ∃ g : V F ≃ₗ[F] V F, S i →
      g (e F) = p.b i ∧ ∀ v, p.row i (g v) = v.2 := by
    by_cases si : S i
    · have z := (singleton_tests (h i si) (i := i) rfl).1
      obtain ⟨g,hg⟩ := chooseFrame _ _ (ha.2 i) (ha.1 i) z
      exact ⟨g,fun _ => hg⟩
    · exact ⟨LinearEquiv.refl _ _,fun hi => (si hi).elim⟩
  choose g hg using ex
  refine ⟨p.rebase g,p.rebase_same g,?_⟩
  intro i si
  refine ⟨(g i).injective ?_,fun v => ?_⟩
  · rw [(hg i si).1]
    exact congrFun (p.rebase_b g) i
  · rw [rebase_row,(hg i si).2]

def adjust (A : Block F) : V F →ₗ[F] F :=
  ((A (f F)).2 - (A (e F)).1) • LinearMap.fst F F F -
    (A (f F)).1 • LinearMap.snd F F F

omit [Infinite F] [Fintype I] [DecidableEq I] in
theorem adjust_correct (A : Block F) (hA : (A (e F)).2 = 0) (v : V F) :
    A v + adjust A v • e F + (-(A (f F)).2) • v = 0 := by
  rw [image A v]
  apply Prod.ext <;>
    simp only [adjust,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.fst_apply,
      LinearMap.snd_apply,Prod.fst_add,Prod.snd_add,smulFirst,smulSecond,smul_eq_mul,hA,
      Prod.fst_zero,Prod.snd_zero]
  · change _ + _ * (1:F) + _ = 0
    ring
  · change _ + _ * (0:F) + _ = 0
    ring

def adjustAll (p : Net I F) :=
  ∑ i, adjust (p.block i i) ∘ₗ pr i

omit [Infinite F] in
theorem adjustAll_ins (p : Net I F) (i : I) (v : V F) :
    p.adjustAll (ins i v) = adjust (p.block i i) v := by
  unfold adjustAll
  rw [LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem normalize (ha : p.Active) (h : p.Singles S) :
    ∃ q : Net I F, Same p q ∧ q.Frame S := by
  obtain ⟨r,hr,fr⟩ := align_all ha h
  let d := fun i => -(r.block i i (f F)).2
  let s := r.feed r.adjustAll
  refine ⟨s.offset d,hr.trans ((r.feed_same r.adjustAll).trans (s.offset_same d)),?_⟩
  intro i hi
  refine ⟨(fr i hi).1,(fr i hi).2,?_⟩
  have emptyH := (singleton_tests ((hr.singles h) i hi) (i := i) rfl).2
  rw [H,(fr i hi).1,(fr i hi).2] at emptyH
  apply LinearMap.ext
  intro v
  change ((r.feed r.adjustAll).C + X d) (ins i v) i = 0
  rw [LinearMap.add_apply, Pi.add_apply, feed_C, Pi.add_apply, Pi.smul_apply,
    adjustAll_ins,(fr i hi).1,X_apply,ins_apply,if_pos rfl]
  exact adjust_correct _ emptyH v

end Net
end SymbolicRank

