import NR15.Root.HallOutline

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

theorem Raw.interval (p : i ∈ V) (q : j ∈ V) (l : i < j) (a : (e i).area ≠ (e j).area)
    (b : k ∈ V) (eq : (e k).area = (e i).area) : k < j := by
  by_contra! n
  rcases n.eq_or_lt with rfl|n
  · exact a eq.symm
  exact a (r₀.block.interval _ p _ q _ b l n eq.symm)

theorem Raw.between (p : i ∈ V) (q : j ∈ V) (l : i < j) (a : (e i).area ≠ (e j).area)
    (b : k ∈ V) (eq : (e k).area = (e j).area) : i < k := by
  by_contra! n
  rcases n.eq_or_lt with rfl|n
  · exact a eq
  exact a ((r₀.block.interval _ b _ p _ q n l eq).symm.trans eq)

theorem Raw.reuse (g : Light R V (logical K e (incoming e)) H)
    (q : j ∈ V ∩ H) (s : k ∈ V) (u : (e k).area = (e j).area) :
    k ∈ H ∨ out e k = out e j := by
  obtain ⟨t,m⟩ := mem_inter.mp q
  rcases ((r₀.valid _ s).link (r₀.valid _ t) (r₀.same s t u)).2 with h|h
  · exact .inr h
  left
  by_contra n
  obtain ⟨i,v,y⟩ := g.lit _ q
  have a := g.quiet k s n i v
  simp only [logical,Tilt.col,incoming,patchRow,u,h] at a
  exact y a

theorem Raw.late (g : Light R V (logical K e (incoming e)) H)
    (dag : Triangle H (V ∩ H) (logical K e (incoming e)))
    (p : i ∈ V) (q : j ∈ V ∩ H) (l : i < j)
    (d : Disjoint (e i).area (e j).area)
    (b : k ∈ V) (u : (e k).area = (e i).area) :
    logical K e (incoming e) k j = 0 := by
  obtain ⟨t,m⟩ := mem_inter.mp q
  by_cases a : k ∈ H
  · obtain ⟨y,s⟩ := r₀.nonempty p
    exact dag k (mem_inter.mpr ⟨b,a⟩) j m
      (r₀.interval p t l (fun h => disjoint_left.mp d s (h ▸ s)) b u).le
  exact g.quiet _ b a _ m

end NR15.Root.Hall
