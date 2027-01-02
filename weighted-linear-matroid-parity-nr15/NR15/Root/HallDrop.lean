import NR15.Root.HallLast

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
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}


variable {e' : ℕ → Role I F} {q : Section I F}
variable (w : Last K h ρ S U R V H e i)
include w
local notation "top" => Role.area (e i)
local notation "r₁" => below e (top) R
local notation "v₁" => below e (top) V
local notation "h₁" => below e (top) H


theorem Last.vkeep (a : j ∈ (v₁)) (d : k ∈ V)
    (m : (e j).area = (e k).area) : k ∈ (v₁) :=
  in_below.mpr ⟨d,fun p => (in_below.mp a).2 (m.trans p)⟩

theorem Last.remove :
    File K h ρ (S \ (top)) U (r₁) (v₁) e := by
  have y : (v₁) ⊆ V := filter_subset ..
  have z : (r₁) ⊆ R := filter_subset ..
  refine ⟨w.yard.sub sdiff_subset (less_closed w.yard.all w.all),
    w.apart.mono_left sdiff_subset,fun _ a => w.vsub a,w.rank,?_,
    fun _ d => w.source _ (w.drop_units.subset d),?_,
    fun _ d => w.valid _ (y d),?_,?_,?_,fun _ d _ a => w.later _ (y d) _ (y a),?_,?_,?_⟩
  · intro j d b k c
    have n := (mem_sdiff.mp (w.drop_units.subset (mem_sdiff.mpr ⟨d,b⟩))).2
    exact w.order _ (z d) n _ (y c)
  · intro l d
    obtain ⟨j,b,t⟩ := w.units _ d
    exact ⟨_,w.drop_units.symm.subset b,t⟩
  · intro j d l u
    exact mem_sdiff.mpr ⟨w.bounded _ (y d) u,disjoint_left.mp (w.off (w.vsub d)) u⟩
  · intro l d
    obtain ⟨j,p,b⟩ := w.covered _ (mem_sdiff.mp d).1
    exact ⟨_,in_below.mpr ⟨p,fun n => (mem_sdiff.mp d).2 (n ▸ b)⟩,b⟩

  · intro j a k d n
    exact (w.split _ (z a) _ (z d) n).imp_right fun v =>
      ⟨in_below.mpr ⟨v.1,(in_below.mp a).2⟩,
        in_below.mpr ⟨v.2.1,(in_below.mp d).2⟩,v.2.2⟩
  · intro j d T l g L u N r v s
    obtain ⟨k,p,b,L',N',q⟩ := w.first _ (y d) _ _ _ _ _ _ r _ s
    exact ⟨_,w.vkeep d p (by rw [r,q]; rfl),b,L',N',q⟩
  · intro j d T l g L u N r
    obtain ⟨k,p,L',v,q⟩ := w.base _ (y d) _ _ _ _ _ _ r
    exact ⟨_,w.vkeep d p (by rw [r,q]; rfl),L',v,q⟩
  intro j d T l m r a t g
  obtain ⟨k,p,q,f⟩ := w.second _ (y d) _ _ _ r _ t g
  exact ⟨_,w.vkeep d p (by rw [r,q]; rfl),q,f⟩

theorem Last.remaining : Surface K h ρ (S \ (top)) U (r₁) (v₁) (h₁) e := by
  refine ⟨w.remove,w.bound.restrict (filter_subset ..),⟨?_,?_,?_⟩,?_⟩
  · exact filter_subset_filter _ w.exposed.sub
  · intro i d
    exact in_below.mpr ⟨w.exposed.base (w.drop_units.subset d),
      (in_below.mp (mem_sdiff.mp d).1).2⟩
  · intro j d g k y t
    exact w.exposed.quiet _ (in_below.mp d).1
      (fun n => g (in_below.mpr ⟨n,(in_below.mp d).2⟩)) _ (in_below.mp y).1 t
  intro j d
  obtain ⟨k,q,b⟩ := w.awake _ (in_below.mp d).1
  have x := w.vkeep d (mem_inter.mp q).1 b
  exact ⟨_,mem_inter.mpr ⟨x,in_below.mpr ⟨(mem_inter.mp q).2,(in_below.mp x).2⟩⟩,b⟩

end NR15.Root.Hall
