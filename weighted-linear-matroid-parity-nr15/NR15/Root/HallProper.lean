import NR15.Root.HallStar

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

variable {E J D H : Finset ℕ} (w : Trial K h ρ S U R V e t)
include w

omit w in
structure Proper (h : I → I) (P V : Finset ℕ) (e : ℕ → Role I F)
    (Y : ℕ → Finset I) : Prop where
  source : ∀ i ∈ P \ V, Y i = domain e i
  live : ∀ i ∈ P ∩ V, Live h (e i).area (Y i)
  same : ∀ i ∈ P ∩ V, (e i).tier ≠ true → Y i = domain e i

theorem Trial.second_ray (p : i ∈ V) (n : (e i).tier ≠ true) :
    Realizes K h (e i).area (weight e i) (domain e i) (incoming e i) := by
  have z := w.valid i p
  have s := w.bounded i p
  obtain ⟨T,l,m,r⟩ := Valid_second z n
  rw [weight,domain,incoming,r]
  rw [r] at z s
  exact star_ray w.yard z.1 s z.2.1 z.2.2

theorem Trial.proper (a : Best R (test K V e t (incoming e)) P) :
    Proper h P V e (chosen e) := by
  refine ⟨?_,?_,?_⟩
  · intro i p
    obtain ⟨l,_,r⟩ := w.source i (sdiff_subset_sdiff a.sub (Subset.refl _) p)
    rw [chosen,domain,r]
    rfl
  · intro i p
    by_cases n : (e i).tier = true
    · obtain ⟨T,l,f,L,u,N,r⟩ := unpack n
      obtain ⟨_,x,_⟩ := (w.brand a p r).actual
      rw [chosen,r]
      exact x
    obtain ⟨T,l,m,r⟩ := Valid_second (w.valid _ (mem_inter.mp p).2) n
    have d := (w.second_ray (mem_inter.mp p).2 n).1
    rw [chosen,r]
    rw [domain,r] at d
    exact d
  intro i p n
  obtain ⟨T,l,m,r⟩ := Valid_second (w.valid _ (mem_inter.mp p).2) n
  rw [chosen,domain,r]
  rfl

theorem Trial.chosen_at (b : Proper h P V e Y) : Bay.Chosen K P V (domain e) Y := by
  refine ⟨?_,b.source,?_⟩
  · intro i p
    by_cases g : i ∈ V
    · have d := mem_inter.mpr ⟨p,g⟩
      by_cases n : (e i).tier = true
      · obtain ⟨T,l,f,L,u,N,r⟩ := unpack n
        have z := (b.live _ d).1
        rw [domain,r]
        rw [r] at z
        exact z
      exact (b.same _ d n).subset
    exact (b.source _ (mem_sdiff.mpr ⟨p,g⟩)).subset
  intro i p
  exact (w.yard.sub (w.bounded _ (mem_inter.mp p).2)
    (w.valid _ (mem_inter.mp p).2).closed).flat (b.live _ p)

end NR15.Root.Hall
