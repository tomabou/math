import NR15.Root.HallChannel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} 

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {W : ℕ → Finset I} {f₀ : ℕ → I → F}
variable (u : Channel K h S V H e J Y f₀) (z : Casts K h J Y f₀ W)

theorem Casts.sub (p : i ∈ J) (z : Casts K h J Y f₀ W) : W i ⊆ Y i := by
  obtain ⟨_,r⟩ := z.each i p
  exact r.narrow

include u z

theorem Channel.closed (p : i ∈ J) : AllOrNone h (W i) := by
  obtain ⟨_,r⟩ := z.each i p
  exact reached_closed r (u.post i p).all

theorem Channel.unseen (p : i ∈ J) (t : On (W i) x) : Unseen (Y i) (f₀ i) x := by
  obtain ⟨_,r⟩ := z.each i p
  refine ⟨t.mono r.narrow,?_⟩
  rw [dotProduct_comm,dot_on (b:=0) t r.dark,dotProduct_zero]

theorem Channel.split (p : i ∈ J) :
    ∃ L ⊆ Space K h (Y i) (f₀ i), Broom K h (Y i \ W i) (W i) L := by
  obtain ⟨_,r⟩ := z.each i p
  exact reached_broom r (u.post i p)

theorem Channel.across (p : i ∈ J) (q : j ∈ J) (n : i ≠ j) (m : l ∈ W i) (t : r ∈ W j) :
    K l r = 0 := by
  have a := u.face _ p _ q n _ _ (u.unseen z p (on_axis m)) (u.unseen z q (on_axis t))
  rwa [Hollow.link,axis_dot,mulVec,dot_axis] at a

theorem Channel.hidden (m : x ∈ resident e V S) : ∀ l ∈ pending J W, (K *ᵥ x) l = 0 := by
  intro l p
  obtain ⟨i,v,w⟩ := mem_biUnion.mp p
  have a := u.prior _ v _ m _ (u.unseen z v (on_axis w))
  rwa [Hollow.link,(u.post _ v).form.skew,axis_dot,neg_eq_zero] at a

end NR15.Root.Hall
