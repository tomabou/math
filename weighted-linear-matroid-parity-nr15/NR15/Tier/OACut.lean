import NR15.Tier.OAFactor
/-! A section in front of its suffix. The first differing
section takes precedence over later continuations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

structure Cut (K : Matrix I I F) (h : I → I) (S T : Finset I) (ι : I → ℕ) : Prop where
  stars : Stars K h
  left : AllOrNone h S
  right : AllOrNone h T
  dis : Disjoint S T
  ord : StarOrder h ι
  prior : Before ι T S

def Next (h : I → I) (T Y : Finset I) := Y = ∅ ∨ Live h T Y

theorem Next.sub (y : Next h T Y) : Y ⊆ T := by
  rcases y with rfl|l
  · exact Finset.empty_subset _
  exact l.1

theorem Ends.next (e : Ends K h T f i Y) : Next h T Y :=
  e.elim (fun z => .inl z.1) (fun z => .inr z.hit.1)

namespace Cut
variable (p : Cut K h S T ι)
include p

theorem decompose (w : Won (Realizes K h (S ∪ T) f) g Q) :
    Q ⊆ T ∨ ∃ X Y, Live h S X ∧ Next h T Y ∧ Q = X ∪ Y := by
  have a := w.hit.1
  by_cases q : (Q ∩ S).Nonempty
  · refine .inr ⟨Q ∩ S,Q ∩ T,⟨inter_subset_right,restrict_choice p.left a.2.1,q⟩,?_,?_⟩
    · by_cases y : (Q ∩ T).Nonempty
      · exact .inr ⟨inter_subset_right,restrict_choice p.right a.2.1,y⟩
      exact .inl (not_nonempty_iff_eq_empty.mp y)
    rw [← inter_union_distrib_left,inter_eq_left.mpr a.1]
  exact .inl fun _ m => (mem_union.mp (a.1 m)).resolve_left fun u =>
    q ⟨_,mem_inter.mpr ⟨m,u⟩⟩

theorem live (x : Live h S X) (y : Next h T Y) : Live h (S ∪ T) (X ∪ Y) := by
  rcases y with rfl|y
  · rw [union_empty]
    exact ⟨x.1.trans subset_union_left,x.2⟩
  exact valid_union p.left p.right p.dis x.1 x.2.1 y

theorem earlier {D E : Finset I} (a : X ⊆ S) (b : Y ⊆ T) (c : D ⊆ S) (d : E ⊆ T)
    (v : Higher h ρ ι (X ∪ Y) (D ∪ E)) :
    Higher h ρ ι X D ∧ (D = X → Higher h ρ ι Y E) := by
  rw [union_comm X,union_comm D] at v
  exact p.prior.split p.ord b a d c v

theorem changed (x : Live h S X) (y : Next h T Y)
    (z : Higher h ρ ι (X ∪ Y) Q) : ¬ Q ⊆ T := by
  intro q
  have l : Higher h ρ ι (X ∪ Y) (∅ ∪ Q) := by simpa using z
  exact no_empty h ρ ι x.2.2
    (p.earlier x.1 y.sub (Finset.empty_subset _) q l).1

end Cut
end NR15.Tier.OA
