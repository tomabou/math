import NR53.UseStep
import NR53.RecoverFees

/-! After regrouping, assign the union of the old ID blocks to the new owner. Disjointness and the exact additive fee are preserved. -/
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

structure Account (Q : H → Tagged F I D) (S : Set H) (l : D → ℤ) (B : H → Set D) : Prop where
  price : ∀ i ∈ S, Priced (Q i) (B i) l
  dis : S.PairwiseDisjoint B
  blank : ∀ i ∈ S, Q i ∅ 0 0 1 1

def blocks (B : H → Set D) (f : H → G) (i : G) := {j | ∃ k, f k = i ∧ j ∈ B k}

variable {l : D → ℤ} {B : H → Set D} {R : G → Tagged F I D}

omit [Fintype I] [DecidableEq I] in
theorem Account.next (q : Account Q (f ⁻¹' Y) l B)
    (d : ∀ i, Takes (parts Q f i) (R i) M)
    (h : ∀ i ∈ Y, R i ∅ 0 0 1 1) : Account R Y l (blocks B f) := by
  refine ⟨?_,?_,h⟩
  · intro i t J w b x y g
    obtain ⟨a,⟨v,u,r⟩,_⟩ := d i g
    have m : {k | f k = i} ⊆ f ⁻¹' Y := by
      intro k e
      change f k ∈ Y
      rwa [show f k = i from e]
    exact use_priced (S:={k | f k = i}) (B:=B) (Z:=blocks B f i) (fun k e => q.price k (m e))
      (fun _ h _ r => q.dis (m h) (m r)) (fun k e _ y => ⟨k,e,y⟩) r
  · intro i t j u e
    refine Set.disjoint_left.mpr ?_
    rintro k ⟨a,r,v⟩ ⟨b,s,p⟩
    have g : a ≠ b := by rintro rfl;exact e (r.symm.trans s)
    exact Set.disjoint_left.mp (q.dis (show a ∈ f ⁻¹' Y from (show f a ∈ Y from r.symm ▸ t))
      (show b ∈ f ⁻¹' Y from (show f b ∈ Y from s.symm ▸ u)) g) v p

end NR53.Wedge.Recover
