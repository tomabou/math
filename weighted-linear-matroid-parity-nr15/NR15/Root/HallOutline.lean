import NR15.Root.HallSpan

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

theorem Raw.same (p : i ∈ V) (q : j ∈ V) (d : (e i).area = (e j).area) :
    (e i).region = (e j).region := by
  by_cases z : i = j
  · rw [z]
  obtain ⟨l,m⟩ := r₀.nonempty p
  exact ((r₀.split _ (r₀.sub p) _ (r₀.sub q) z).resolve_left fun t =>
    disjoint_left.mp t m (d ▸ m)).2.2

theorem Raw.outline (q : j ∈ V) (g : ∀ k ∈ V, (e k).area = (e j).area →
      ∀ y, Unseen (domain e k) (weight e k) y → y ⬝ᵥ f = 0)
    (n : ∀ k ∈ V, (e k).area = (e j).area → f (out e k) = 0) :
    ∀ l ∈ (e j).area, f l = 0 := by
  have a (k) (m : k ∈ V) (s : (e k).area = (e j).area) :
      ∀ l ∈ domain e k, f l = 0 :=
    (r₀.ends m).off (fun y p => by rw [dotProduct_comm]; exact g k m s y p)
      (by rw [dot_axis,n _ m s])
  by_cases z : (e j).tier = true
  · obtain ⟨T,l,g,L,p,N,d⟩ := unpack z
    have y := a j q rfl
    rw [domain,d] at y
    rw [d]
    exact y
  obtain ⟨T,l,m,d⟩ := Valid_second (r₀.valid _ q) z
  rw [d]
  intro i p
  by_cases y : i = l
  · have b := a j q rfl
    rw [domain,d] at b
    exact b _ (y.symm ▸ mem_insert_self ..)

  obtain ⟨k,w,u,_,_⟩ := r₀.second _ q _ _ _ d _ p y
  have c := n k w (by rw [u,d]; rfl)
  rw [out,u] at c
  exact c

theorem Raw.across (p : i ∈ V) (q : j ∈ V) (d : Disjoint (e i).area (e j).area)
    (g : ∀ k ∈ V, (e k).area = (e i).area →
      ∀ m ∈ V, (e m).area = (e j).area → logical K e (incoming e) k m = 0)
    (u : Unseen (domain e i) (weight e i) x) :
    ∀ l ∈ (e j).area, (K *ᵥ x) l = 0 := by
  refine r₀.outline q ?_ ?_
  · intro k m s y v
    exact r₀.wall _ m _ p (s.symm ▸ d.symm) _ _ v u
  intro m t l
  refine r₀.span p u ?_
  intro k y z
  have a := g k y z m t l
  have e₀ : (e m).area ≠ (e k).area := by
    rw [l,z]
    obtain ⟨b,n⟩ := r₀.nonempty p
    exact fun q => disjoint_left.mp d n (q.symm ▸ n)
  rw [logical,Tilt.col,patchRow,ite_eq_right e₀] at a
  exact a

end NR15.Root.Hall
