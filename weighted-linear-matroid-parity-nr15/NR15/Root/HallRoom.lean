import NR15.Root.HallBroom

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

variable (r₀ : Raw K h ρ S U R V e)
include r₀

def resident (e : ℕ → Role I F) (V : Finset ℕ) (T : Finset I) : Set (I → F) :=
  {x | ∃ i ∈ V, (e i).area ⊆ T ∧ Unseen (domain e i) (weight e i) x}

theorem Raw.resident_on (m : x ∈ resident e V T) : On T x := by
  obtain ⟨i,p,b,u⟩ := m
  exact u.1.mono ((r₀.valid _ p).contained.trans b)

theorem Raw.resident_apart (m : x ∈ resident e V T) (n : y ∈ resident e V X)
    (d : Disjoint T X) : Hollow.link K x y = 0 := by
  obtain ⟨i,p,b,u⟩ := m
  obtain ⟨j,q,c,v⟩ := n
  exact r₀.wall _ p _ q (d.mono b c) _ _ u v

theorem Raw.zone (m : i ∈ V) : Covered K h (e i).area (resident e V (e i).area) := by
  intro X s q
  rcases X.eq_empty_or_nonempty with rfl|n
  · exact ⟨_,pane_nil⟩
  have v := r₀.valid _ m
  have z := (r₀.yard.sub (r₀.bounded _ m) v.closed).flat ⟨s,q,n⟩
  by_cases a : (e i).tier = true
  · obtain ⟨T,l,g,L,u,N,d⟩ := unpack a
    have t : (e i).area = domain e i := by rw [domain,d]; rfl
    exact ⟨_,pane_one (f:=weight e i) z fun _ y =>
      ⟨_,m,Subset.rfl,⟨y.1.mono (s.trans t.subset),y.2⟩⟩⟩
  obtain ⟨T,l,k,d⟩ := Valid_second v a
  rw [d] at v s
  have b : X ∩ T = X := inter_eq_left.mpr s
  obtain ⟨j,p,u,y⟩ := UnitStar.subset v.1 q (b.symm ▸ n)
  rw [b] at y
  obtain ⟨r,w,t,_⟩ := r₀.second _ m _ _ _ d _ p u
  refine ⟨_,pane_one (f:=axis F j) z fun x h => ⟨r,w,?_,?_⟩⟩
  · rw [d,t]; exact Subset.rfl
  rw [domain,weight,t]
  rw [y] at h
  exact h

omit r₀ in
theorem resident_mono (s : T ⊆ X) : resident e V T ⊆ resident e V X := by
  rintro _ ⟨i,p,b,u⟩
  exact ⟨i,p,b.trans s,u⟩

end NR15.Root.Hall
