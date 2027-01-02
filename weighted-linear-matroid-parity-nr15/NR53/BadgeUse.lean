import NR53.UsePayment
import NR53.UseStep

/-! Transport labeled products by sending each old owner to a distinct new owner. The token set and both exterior components are unchanged. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge.Recover
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {P : FamilyOut F I} {p s : I → ℤ} {j : I} {L : Set I}
  {d : F} {z v : I → F} {w b : ℤ} {x : Ext F (I → F)}

variable {D : Type} [DecidableEq D] {A : Tagged F I D}
    {Q : H → Tagged F I D} {S : Set H} {J : Finset D} {y : Ext F (I → F)}
variable {G : Type} {T : Set H} {K : Finset D} {u e : ℤ} {a c : Ext F (I → F)}
  {f : H → G} {Y : Set G}
variable {M : Ext F (I → F) → Ext F (I → F)} {axes : I → H}
  {Q' : H → Tagged F I D}

omit [Fintype I] [DecidableEq I]

theorem Use.shift_owner {R : G → Tagged F I D} {g : G → H}
    (q : Use Q S J w b x y)
    (e : ∀ k ∈ S, ∃ i ∈ Y, g i = k ∧ Q k = R i) : Use R Y J w b x y := by
  induction q generalizing Y with
  | empty => exact .empty _
  | @take S k w b u d x y a c J K m v _ ih =>
    obtain ⟨i,n,r,p⟩ := e k m
    refine .take n (p ▸ v) (ih ?_)
    intro k' t
    obtain ⟨j,h,l,f⟩ := e k' t.1
    refine ⟨j,⟨h,?_⟩,l,f⟩
    rintro (e : j = i)
    exact t.2 (l.symm.trans ((congrArg g e).trans r))

theorem Use.weaker (q : Use Q S J w b x y)
    (e : ∀ k ∈ S, ∀ J w b x y, Q k J w b x y → Q' k J w b x y) :
    Use Q' S J w b x y := by
  induction q with
  | empty => exact .empty _
  | take m v _ ih => exact .take m (e _ m _ _ _ _ _ v) (ih fun k t => e k t.1)

end NR53.Wedge.Recover
