import NR53.RecoverTags
import NR53.GatherWedge

/-! Regrouping the children of a physical part preserves every declared original ID. No choice of a leading monomial is needed for this direction. -/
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

omit [Fintype I] [DecidableEq I]

theorem Use.weaken (h : Use Q S J w b x y) (r : S ⊆ T) : Use Q T J w b x y := by
  induction h generalizing T with
  | empty => exact .empty _
  | take v q _ e => exact .take (r v) q (e (Set.sdiff_subset_sdiff_left r))

theorem Use.attach (h : Use Q S J w b x y) (m : Use Q T K u e a c) (n : Disjoint S T) :
    Use Q (S ∪ T) (J ∪ K) (w+u) (b+e) (x*a) (y*c) := by
  induction h with
  | empty => simp only [empty_union,zero_add,one_mul]; exact m.weaken Set.subset_union_right
  | @take S k w b u d x y a c J L r q _ i =>
    rw [union_assoc,add_assoc,add_assoc,mul_assoc,mul_assoc]
    refine .take (Or.inl r) q ((i (n.mono_left Set.sdiff_subset)).weaken ?_)
    have v := Set.disjoint_left.mp n r
    grind

def parts (Q : H → Tagged F I D) (f : H → G) (i : G) := Use Q {k | f k = i}

theorem Use.gather (r : Use (parts Q f) Y J w b x y) :
    Use Q (f ⁻¹' Y) J w b x y := by
  induction r with
  | empty => exact .empty _
  | @take Y i w b u d x y a c J K h v _ m =>
    apply (Use.attach v m ?_).weaken
    · intro j e
      rcases e with e|e
      · change f j ∈ Y
        rwa [show f j = i from e]
      · exact e.1
    · exact Set.disjoint_left.mpr (fun _ e t => t.2 e)

end NR53.Wedge.Recover
