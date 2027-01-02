import NR15.Root.HallOffset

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

structure Passage (K B : Matrix I I F) (h k : I → I) (ρ : I → ℕ) (d : I → I)
    (S U T Z : Finset I) (R V : Finset ℕ) (e : ℕ → Role I F)
    (t : Bool → I) (P : Finset ℕ) : Prop extends Ok K h ρ S U R V e t P where
  block : Range V e
  route : Morph K B h k ρ d S (pieces P V e) T
  flush : Flush K (mass e t P) B Z
  support : T ⊆ Z
  singles : U \ coins P V e ⊆ Z
  away : Disjoint T (U \ coins P V e)

def reserve (k : I → I) (T : Finset I) (e : ℕ → Role I F) (i : ℕ) :=
  carry k T (e i).area

variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w

theorem Passage.stored (q : j ∈ V) : Yard B k₀ (reserve k₀ T e j) :=
  w.route.after.sub w.route.carry_sub (w.route.carry_closed (w.valid _ q).closed)

theorem Passage.stock (q : j ∈ V) : reserve k₀ T e j ⊆ T := w.route.carry_sub

theorem Passage.part (m : j ∈ P ∩ V) :
    pieces P V e ∩ (e j).area = chosen e j := w.piece w.apart_at w.picked m

theorem Passage.split_first (m : j ∈ change P V e)
    (q : Unseen (chosen e j ∪ reserve k₀ T e j) (weight e j) x) : Offset K S e j x := by
  obtain ⟨z,d⟩ := mem_change.mp m
  obtain ⟨p,v⟩ := mem_inter.mp z
  have h := (w.valid _ v).closed
  have eq : (e j).area = domain e j := by
    obtain ⟨A,l,f,L,u,N,a⟩ := unpack d
    rw [domain,a]; rfl
  let D := reserve k₀ T e j \ S
  have s : chosen e j ∪ reserve k₀ T e j ⊆ domain e j ∪ D := by
    intro i b
    rcases mem_union.mp b with a|a
    · exact mem_union_left _ (w.selection.sub _ p a)
    by_cases y : i ∈ S
    · rcases w.route.upper h a with n|⟨l,u,t,rfl⟩
      · exact mem_union_left _ (eq ▸ n)
      exact False.elim ((w.route.fork _ (mem_inter.mp u).1 t).2 y)
    exact mem_union_right _ (mem_sdiff.mpr ⟨a,y⟩)

  obtain ⟨a,b,u,t,rfl⟩ := on_split (q.1.mono s)
  have l : Guard K S (e j).area b := by
    refine Guard.of_on (Q:=D) (disjoint_left.mpr (fun _ n c => (mem_sdiff.mp c).2 n)) ?_ t
    intro i g
    obtain ⟨p,n⟩ := mem_sdiff.mp g
    rcases w.route.upper h p with y|⟨k,w₀,a,rfl⟩
    · exact False.elim (n (w.bounded _ v y))
    exact ⟨k,(mem_inter.mp w₀).2,(w.route.fork _ (mem_inter.mp w₀).1 a).1⟩
  refine ⟨a,b,⟨u,?_⟩,l,rfl⟩
  have y := q.2
  rwa [dotProduct_add,dot_on (a:=b) (b:=0) (w.block.localAt _ v)
    (fun i m => l.1 _ (w.bounded _ v m)),dotProduct_zero,add_zero] at y

end NR15.Root.Hall
