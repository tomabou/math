import NR15.Root.HallChannels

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

theorem Covered.up {X X' : Set (I → F)} (m : Covered K h S X) (t : X ⊆ X') :
    Covered K h S X' := by
  intro Y s q
  obtain ⟨D,a⟩ := m _ s q
  exact ⟨D,a.sub,a.all,a.dis,a.flat,a.wall,fun _ y _ w => t (a.span _ y _ w)⟩

def streams (K : Matrix I I F) (h : I → I) (D : Finset ℕ)
    (Y : ℕ → Finset I) (f : ℕ → I → F) (W : ℕ → Finset I) : Set (I → F) :=
  {x | ∃ i ∈ D, x ∈ Space K h (Y i) (f i) ∧ On (Y i \ W i) x ∧
    ∀ l ∈ W i, (K *ᵥ x) l = 0}

theorem streams_mono (p : D ⊆ J) :
    streams K h D Y f₀ W ⊆ streams K h J Y f₀ W := by
  rintro _ ⟨i,v,l⟩
  exact ⟨_,p v,l⟩

include u z

theorem Channel.still (s : D ⊆ J) : AllOrNone h (cleared D Y W) := by
  intro l p k g
  obtain ⟨i,m,q⟩ := mem_biUnion.mp p
  exact mem_biUnion.mpr ⟨i,m,less_closed (u.post _ (s m)).all (u.closed z (s m)) _ q _ g⟩

theorem Channel.cover (s : D ⊆ J) : Covered K h (cleared D Y W) (streams K h D Y f₀ W) := by
  induction D using Finset.induction_on with
  | empty => simp only [cleared,Finset.biUnion_empty]; exact covered_nil
  | @insert i D n ih =>
    have m := s (mem_insert_self ..)
    have b := (subset_insert ..).trans s
    obtain ⟨L,t,a⟩ := u.split z m
    have d : Disjoint (Y i \ W i) (cleared D Y W) := by
      rw [cleared,disjoint_biUnion_right]
      exact fun j p => (u.apart _ m _ (b p) (fun w => n (w.symm ▸ p))).mono
        sdiff_subset sdiff_subset

    rw [cleared,biUnion_insert]
    refine a.squares.union (ih b) (u.post _ m).form
      (less_closed (u.post _ m).all (u.closed z m)) (u.still z b) d ?_ ?_
      (streams_mono (subset_insert ..))
    · rintro x q y ⟨j,r,h,_⟩
      exact u.face _ m _ (b r) (fun w => n (w.symm ▸ r)) x y
        ((u.post _ m).ambient (t q)) ((u.post _ (b r)).ambient h)
    exact fun _ r => ⟨i,mem_insert_self ..,t r,a.on _ r,a.silent _ r⟩

end NR15.Root.Hall
