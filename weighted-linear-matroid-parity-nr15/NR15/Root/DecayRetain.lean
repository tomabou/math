import NR15.Root.DecayStar

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Decay
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Hall Cargo
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T X Q D U : Finset I}
    {h k d : I → I} {χ : I → Bool} {ρ : I → ℕ} {x y z : I} {i j n : ℕ}
    {R V H P J : Finset ℕ} {e e' : ℕ → Role I F} {t : Bool → I}


variable {f a : I → F}

variable {Z : Finset I} {Y : ℕ → Finset I} {v : ℕ → I → F}
    (w : Passage K B h k ρ d S U T Z R V e t P)
    (mv : Moved K t R V P e v)
    (cs : Casts B k (change P V e) (reserve k T e) (fun i => K *ᵥ v i) Y)

include w

theorem retained_height (p : i ∈ retained T e P V) :
    height k (reserve k T e i) ≤ height h (e i).area := by
  obtain ⟨m,u⟩ := mem_retained.mp p
  rcases u with y|y
  · obtain ⟨r,g⟩ := w.free_station m y
    have l := (w.free_state m y).2
    rw [r]
    by_cases z : ∃ x, UnitStar h x (e i).area
    · obtain ⟨x,z⟩ := z
      have e₀ : k x = x := (g x z.mem).trans z.1
      have p₀ : UnitStar k x (e i).area := by
        refine ⟨e₀,fun j => ⟨fun b => (g _ b).trans ((z.2 _).mp b),
          fun b => l _ z.mem _ (b.trans e₀.symm)⟩⟩
      rw [height_star p₀,height_star z]
    unfold height
    rw [ite_eq_right z]
    split <;> omega
  obtain ⟨a,_,_,b,_⟩ := w.star p y.1
  rw [height_star b,height_star a]

theorem retained_apart (p : i ∈ retained T e P V) (q : j ∈ change P V e) :
    Disjoint (e i).area (e j).area := by
  obtain ⟨m,y⟩ := mem_retained.mp p
  obtain ⟨d,t⟩ := mem_change.mp q
  obtain ⟨a,b⟩ := mem_inter.mp d
  rcases y with y|y
  · exact y _ a
  refine (w.split _ (w.sub m) _ (w.sub b) (fun e₀ => y.1 (e₀.symm ▸ t))).resolve_right ?_
  intro g
  have z := g.2.2
  obtain ⟨_,_,_,v⟩ := Valid_second (w.valid _ m) y.1
  obtain ⟨_,_,_,_,_,_,s⟩ := unpack t
  rw [v,s] at z
  contradiction

local notation "s'₀" => axesNext k T e P V J
local notation "v'₀" => liveNext k T e P V J
local notation "e'₀" => current k T e P
def groups (e : ℕ → Role I F) (J : Finset ℕ) := J.biUnion fun i => (e i).area

theorem retained_point (p : x ∈ (s'₀)) :
    x ∈ T ∧ retreat h k T x ∈ S \ groups e (change P V e) ∧
      level k (v'₀) (e'₀) x ≤ level h V e (retreat h k T x) := by
  obtain ⟨i,m,b⟩ := mem_biUnion.mp p
  have i₀ := (lit_iff.mp m).1
  have y := (mem_retained.mp i₀).1
  rw [w.kept_area i₀] at b
  have z := retreat_closed w.route (w.valid _ y).closed b
  refine ⟨w.stock y b,mem_sdiff.mpr ⟨w.bounded _ y z,?_⟩,?_⟩
  · intro n
    obtain ⟨j,d,t⟩ := mem_biUnion.mp n
    exact disjoint_left.mp (retained_apart w i₀ d) z t
  rw [level_at w.toFile y z]
  exact Finset.sup_le (by
    intro j m
    have v := (lit_iff.mp m).1
    have y' := (mem_retained.mp v).1
    split
    next n =>
      rw [w.kept_area v] at n ⊢
      have g := retreat_closed w.route (w.valid _ y').closed n
      exact le_trans (retained_height w v)
        ((level_at w.toFile y' g).symm.trans (level_at w.toFile y z)).le
    exact Nat.zero_le _)

end NR15.Root.Decay
