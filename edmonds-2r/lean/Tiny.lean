import RankTwo

/-! # Restriction to a small set of blocks

If a shift vanishes outside T, its regularity and scalar value can be
checked on T. Translation also commutes with restriction, so one can
test an individual new interaction by including both endpoints in T.
-/
set_option autoImplicit false
noncomputable section
namespace SymbolicRank

variable {I F : Type} [Field F] {T : I → Prop}

def trim (T : I → Prop) : Space I F →ₗ[F] Space (Subtype T) F :=
  LinearMap.pi (fun i => pr i.val)

variable [DecidableEq I] [Fintype (Subtype T)]

def mount (T : I → Prop) [Fintype (Subtype T)] : Space (Subtype T) F →ₗ[F] Space I F where
  toFun := insertSub
  map_add' v w := by simp [insertSub, Finset.sum_add_distrib]
  map_smul' c v := by simp [insertSub, Finset.smul_sum]

@[simp] theorem trim_mount (v : Space (Subtype T) F) : trim T (mount T v) = v :=
  funext (insertSub_in v)

theorem mount_injective (T : I → Prop) [Fintype (Subtype T)] :
    Function.Injective (mount (F := F) T) :=
  Function.LeftInverse.injective (f := mount T) (g := trim T) trim_mount

@[simp] theorem mount_ins (i : Subtype T) (v : V F) :
    mount T (ins i v) = ins i.val v := by
  funext j
  by_cases hj : T j
  · change trim T (mount T (ins i v)) ⟨j,hj⟩ = _
    simp only [trim_mount,ins_apply,ins_apply,Subtype.ext_iff]
  · have ne : j ≠ i.val := fun h => hj (h.symm ▸ i.property)
    rw [ins_apply,if_neg ne]
    exact insertSub_out _ _ hj

theorem mount_X {x : I → F} (on : On T x) (u : Space I F) :
    X x u = mount T (X (fun i : Subtype T => x i.val) (trim T u)) := by
  funext i
  by_cases hi : T i
  · symm
    change trim T (mount T _) ⟨i,hi⟩ = _
    rw [trim_mount]
    rfl
  · rw [X_apply,on i hi,zero_smul]
    exact (insertSub_out _ _ hi).symm

namespace Net
variable {p : Net I F} {x : I → F}

def cut (p : Net I F) (T : I → Prop) [Fintype (Subtype T)] : Net (Subtype T) F where
  C := trim T ∘ₗ p.C ∘ₗ mount T
  a := p.a ∘ₗ mount T
  b := trim T p.b

@[simp] theorem cut_b (p : Net I F) (i : Subtype T) :
    (p.cut T).b i = p.b i.val := rfl

@[simp] theorem cut_row (p : Net I F) (i : Subtype T) :
    (p.cut T).row i = p.row i.val := by
  apply LinearMap.ext
  intro v
  change p.a (mount T (ins i v)) = p.a (ins i.val v)
  rw [mount_ins]

@[simp] theorem cut_block (p : Net I F) (i j : Subtype T) :
    (p.cut T).block i j = p.block i.val j.val := by
  apply LinearMap.ext
  intro v
  change p.C (mount T (ins j v)) i.val = p.C (ins j.val v) i.val
  rw [mount_ins]

@[simp] theorem cut_H (p : Net I F) (i j : Subtype T) :
    (p.cut T).H i j = p.H i.val j.val := by simp [H]

theorem cut_D (p : Net I F) (on : On T x) (v : Space (Subtype T) F) :
    p.D x (mount T v) = mount T ((p.cut T).D (fun i => x i.val) v) := by
  simp only [D, LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply,
    map_sub]
  rw [mount_X on]
  rfl

theorem cut_OK [Fintype I] (p : Net I F) (on : On T x) :
    p.OK x ↔ (p.cut T).OK (fun i => x i.val) := by
  simp only [OK,LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro reg v hv
    apply mount_injective T
    rw [map_zero]
    apply reg
    rw [cut_D p on,hv,map_zero]
  · intro reg v hv
    let w := X (fun i : Subtype T => x i.val) (trim T (p.C v))
    have e : v = mount T w := by
      rw [D,LinearMap.sub_apply,Module.End.one_apply,Module.End.mul_apply,sub_eq_zero] at hv
      exact hv.trans (mount_X on _)
    rw [e,cut_D p on] at hv
    have h : (p.cut T).D (fun i => x i.val) w = 0 := by
      apply mount_injective T
      rw [map_zero]
      exact hv
    rw [e,reg w h,map_zero]

theorem cut_R [Fintype I] (on : On T x) (ok : p.OK x) (u : Space I F) :
    p.R x u = mount T ((p.cut T).R (fun i => x i.val) (trim T u)) := by
  apply R_unique ok
  rw [mount_X on,map_add]
  exact congrArg (mount T) (R_solve ((p.cut_OK on).mp ok) (trim T u))

theorem cut_h [Fintype I] (on : On T x) (ok : p.OK x) :
    p.h x = (p.cut T).h (fun i => x i.val) := by
  rw [h,cut_R on ok]
  rfl

theorem cut_K [Fintype I] (on : On T x) (ok : p.OK x) (v : Space (Subtype T) F) :
    p.K x (mount T v) = mount T ((p.cut T).K (fun i => x i.val) v) := by
  rw [K_eq ok,K_eq ((p.cut_OK on).mp ok)]
  simp only [LinearMap.add_apply,Module.End.one_apply,Module.End.mul_apply,map_add]
  rw [cut_R on ok]
  rfl

theorem cut_move [Fintype I] (on : On T x) (ok : p.OK x) :
    (p.move x).cut T = (p.cut T).move (fun i => x i.val) := by
  apply Net.ext
  · apply LinearMap.ext
    intro v
    change trim T (p.C (p.K x (mount T v))) = _
    rw [cut_K on ok]
    rfl
  · apply LinearMap.ext
    intro v
    change p.a (p.K x (mount T v)) = _
    rw [cut_K on ok]
    rfl
  · change trim T (p.b + p.C (p.R x p.b)) = _
    rw [cut_R on ok,map_add]
    rfl

theorem cut_ScalarTest [Fintype I] (p : Net I F) (on : On T x) :
    p.ScalarTest x ↔ (p.cut T).ScalarTest (fun i => x i.val) := by
  unfold ScalarTest
  rw [← p.cut_OK on]
  exact and_congr_right fun ok => by rw [cut_h on ok]

theorem cut_EdgeTest [Fintype I] (p : Net I F) (on : On T x) (i j : Subtype T) :
    p.EdgeTest i.val j.val x ↔ (p.cut T).EdgeTest i j (fun k => x k.val) := by
  unfold EdgeTest
  rw [← p.cut_OK on]
  exact and_congr_right fun ok => by rw [← cut_move on ok,cut_H]

end Net
end SymbolicRank
