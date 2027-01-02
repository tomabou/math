import NR15.Root.HollowLeft

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

theorem Flush.at_axis (m : Flush K Q B S) (h : i ∈ S) :
    Shift K Q B S (axis F i) (shiftAt K Q i) := by
  refine ⟨on_axis h,shiftAt_on _ _ _,?_,?_⟩
  · intro t v
    refine on_zeros m.prior (fun l p => ?_) v
    have e : (Schur.left K Q * Schur.rows K Q) i l = (Schur.left K Q * Schur.block K Q) i ⟨l,p⟩ := rfl
    rw [shiftAt_value,e,line m.elim.regular,sub_self]
  intro t v
  rw [link,m.prior.skew,link,m.post.skew]
  refine congrArg Neg.neg (dot_on v (fun j e => ?_))
  have a := shiftAt_value K Q i j
  rw [← m.elim.factor h e,link,m.prior.skew,axis_dot] at a
  change _ = B j ⬝ᵥ axis F i
  rw [dot_axis,m.post.entry j i,← a,neg_neg]

def key (K : Matrix I I F) (Q : Finset I) (g : I → F) :=
  Schur.extend Q ((Schur.block K Q)⁻¹ *ᵥ Schur.cut Q g)

theorem key_on (K : Matrix I I F) (Q : Finset I) (g : I → F) :
    On Q (key K Q g) := extend_on _ _ 

theorem key_eq (r : Nonsingular K Q) (g : I → F) (i : I) (m : i ∈ Q) :
    (K *ᵥ key K Q g) i = g i := by
  have e := (key_on K Q g).block_mul K
  have p := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (regular_iff.mp (nonsingular_iff.mp r)))
  rw [key,cut_extend,mulVec_mulVec,p,one_mulVec] at e
  exact congrFun e ⟨i,m⟩

theorem Pile.key_mixed (p : Pile K Q u v H) (h : Half.Inject H) (r : Nonsingular K Q)
    (i : O) : ∃ d, key K Q (u i) = mix v d := by
  classical
  refine p.resolve h r (key_on _ _ _) ⟨axis F i,?_⟩
  intro y q
  rw [link,dot_on q (key_eq r _),dot_axis,mark,dotProduct_comm]

end NR15.Root.Hollow
