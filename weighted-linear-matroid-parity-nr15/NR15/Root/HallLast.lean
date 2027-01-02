import NR15.Root.HallSurface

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

def below (e : ℕ → Role I F) (T : Finset I) (R : Finset ℕ) :=
  R.filter (fun i => Role.area (e i) ≠ T)

theorem in_below : i ∈ below e T R ↔ i ∈ R ∧ (e i).area ≠ T := mem_filter

structure Last (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S U : Finset I)
    (R V H : Finset ℕ) (e : ℕ → Role I F) (i : ℕ) : Prop
    extends Surface K h ρ S U R V H e where
  head : i ∈ V ∩ H
  final : ∀ j ∈ V ∩ H, j ≤ i

variable (w : Last K h ρ S U R V H e i)
include w
local notation "top" => Role.area (e i)
local notation "r₁" => below e (top) R
local notation "v₁" => below e (top) V
local notation "h₁" => below e (top) H

theorem Last.at : i ∈ V := (mem_inter.mp w.head).1
theorem Last.here : i ∈ H := (mem_inter.mp w.head).2
theorem Last.inside : (top) ⊆ S := w.bounded _ w.at
theorem Last.all : AllOrNone h (top) := (w.valid _ w.at).closed

theorem Last.drop (a : j ∈ R) (u : (e j).area = (top)) : j ∈ V :=
  ((w.same a (w.sub w.at) u).elim (fun y => y ▸ w.at) fun v => v.1)

theorem Last.drop_units : (r₁) \ (v₁) = R \ V := by
  ext j
  simp only [mem_sdiff,in_below]
  have p := w.drop (j:=j)
  tauto

theorem Last.off (a : j ∈ (r₁)) : Disjoint (e j).area (top) := by
  obtain ⟨y,t⟩ := in_below.mp a
  exact (w.equalArea y (w.sub w.at)).resolve_right t

theorem Last.earlier (a : j ∈ (r₁)) : j < i := by
  obtain ⟨y,t⟩ := in_below.mp a
  by_cases p : j ∈ V
  · obtain ⟨k,q,g⟩ := w.awake _ p
    by_contra! n
    have d := w.final _ q
    have b : k < i := lt_of_le_of_ne d (fun u => t (by rw [g,u]))
    have c : i < j := lt_of_le_of_ne n (fun u => t (by rw [u]))
    exact t (g.trans (w.bound.interval _ (mem_inter.mp q).1 _ w.at _ p b c g.symm))
  exact w.order _ y p _ w.at

theorem Last.before (a : j ∈ (r₁)) (b : k ∈ R) (u : (e k).area = (top)) : j < k := by
  by_cases x : j ∈ V
  · exact (w.raw w.bound).between x w.at (w.earlier a) (in_below.mp a).2 (w.drop b u) u
  exact w.order _ (in_below.mp a).1 x _ (w.drop b u)

theorem Last.vsub (a : j ∈ (v₁)) : j ∈ (r₁) :=
  in_below.mpr ⟨w.sub (in_below.mp a).1,(in_below.mp a).2⟩

theorem Last.silent (a : j ∈ (v₁)) (p : Unseen (domain e j) (weight e j) x) :
    ∀ l ∈ (top), (K *ᵥ x) l = 0 :=
  w.later _ (in_below.mp a).1 _ w.at (w.earlier (w.vsub a)) (w.off (w.vsub a)) _ p

end NR15.Root.Hall
