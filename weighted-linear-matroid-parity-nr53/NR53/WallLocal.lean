import NR53.WallArranged

/-! At a logged hit, the local arrays determine both the layout
and the sum of record lengths needed by its code. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a
open Route
variable {z₀ : Ordinary.State F} {d₀ : ℕ} {c₀ : HI.Simulation F}
variable {δ : ℝ} {g₀ : Generator F}

section

def DisplaysDepot (z : Ordinary.State F) (d : ℕ) (w : Atlas F) (v : Depot F) :=
  ∃ t ds x y, (logged z d).1 = .hit (t,ds) (d/2) x y ∧
    ∃ o : WallOutput (pairsAt z.1 z.2) (unitsAt z.1 z.2) t (d/2),
      o.Local (ds.map Step2.pivot) ∧ Matches o w v

structure Collect (F : Type) [Field F] [DecidableEq F] where
  sim : HI.Simulation F
  read : Atlas F → Depot F
  spec : ∀ z d, Tall z d →
    DisplaysDepot z d (atlas sim z d) (read (atlas sim z d))

namespace Collect
variable (p : Collect F)

def generator : Generator F where
  sim := p.sim
  bank w := arrange w (p.read w)
  spec z d h := by
    obtain ⟨t,ds,x,y,e,o,u,m⟩ := p.spec z d h
    exact ⟨t,ds,x,y,e,o,u,m.banked (atlas_ok p.sim h e)⟩

theorem volume_le (h : Tall z₀ d₀) :
    let w := atlas p.sim z₀ d₀
    volume w (p.read w) ≤ 5*z₀.1.pairs := by
  obtain ⟨t,ds,x,y,e,o,u,m⟩ := p.spec z₀ d₀ h
  exact m.bound (atlas_ok p.sim h e) u

theorem small : p.generator.Small 5 := by
  intro z d h
  change (d/2+1)*(arrange (atlas p.sim z d) _).1.1 ≤ _
  rw [arrange_size]
  calc
    _ ≤ z.1.rows * (5*z.1.pairs) := Nat.mul_le_mul (brief h) (p.volume_le h)
    _ = 5*(z.1.rows*z.1.pairs) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold spanSize;omega))

theorem total_le (h : Tall z₀ d₀) :
    let w := atlas p.sim z₀ d₀
    (bins w:ℝ) + volume w (p.read w) ≤ (15:ℝ)*amount z₀ := by
  let w := atlas p.sim z₀ d₀
  have l : w.1.1.2 ≤ 5*spanSize z₀.1 := by
    change HI.Capture.extent z₀ ≤ 5*spanSize z₀.1
    have e := h.pos
    unfold HI.Capture.extent HI.reserve HI.span spanSize;omega
  have m : stride w ≤ 2*z₀.1.rows := by
    change 2*(d₀/2)+1 ≤ _
    have := brief h;omega
  have c : bins w + volume w (p.read w) ≤ 15*(z₀.1.rows*spanSize z₀.1) := by
    have a₁ := Nat.mul_le_mul l m
    have a₂ := p.volume_le h
    have a₃ : z₀.1.pairs ≤ z₀.1.rows*spanSize z₀.1 :=
      (show z₀.1.pairs ≤ spanSize z₀.1 by unfold spanSize;omega).trans
        (Nat.le_mul_of_pos_left _ h.pos)
    dsimp only at a₂
    change volume w (p.read w) ≤ _ at a₂
    unfold bins
    nlinarith
  dsimp only [amount]
  exact_mod_cast c

end Collect

end

/-! For every longer odd distance, it suffices to generate the tables
indexed by global bud address and stage. All rearrangement and lookup
costs for the central sweep are discharged here. -/
namespace Collect
variable {p : Collect F}

def Fast (p : Collect F) (δ : ℝ) :=
  Paid F (fun i : Tower F => atlas p.sim i.val.1 i.val.2)
    (fun i => p.read (atlas p.sim i.val.1 i.val.2)) (Bands.charge δ)

theorem Fast.root (u : p.Fast δ) (hδ : 0 < δ) : p.generator.Fast δ := by
  have h : Budget (Bands.charge δ (F := F)) := fun i => (Bands.budget hδ i).1
  apply (Paid.input.pair u).seq
  exact paid_arrange _ _ h 15 (fun i =>
    (p.total_le i.property).trans (by
      rw [show ((15:ℕ):ℝ) = 15 by norm_num]
      exact mul_le_mul_of_nonneg_left
        ((load_le _).trans (load_budget δ i)) (by norm_num)))

theorem Fast.menu (u : p.Fast δ) (hδ : 0 < δ) :
    MenuCost (2+δ) (oneRate (2+δ)) (HI.first F) p.generator.builder.higher.install :=
  ((u.root hδ).builder p.small hδ).menu hδ

end Collect

end NR53.Ladder.Wall
