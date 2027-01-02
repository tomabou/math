import NR15.Flag.StrokeBounds
import NR53.RestartNames
import NR53.LapwingFareGates

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Stroke
open Finset NR53 NR53.Branched NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Front
open scoped Classical
variable {I : Type} {M t k : ℕ} {X Y : I → I → ℤ → Prop}
    {u : I → ℕ} {i j : I} {q : ℤ}

variable {F : Type} [Field F] [DecidableEq F] {r p n h h' : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {L' : Prices r h'}
    {X₀ : ↥S → ↥S → ℤ → Prop} {z : ↥S → ℕ}
    {i₀ j₀ : ↥S} {M₀ : ℕ} {y : ↥S → Bool × ℤ}

open NR53.Branched.Restart
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin n)} {a : Reprice.Task (Ordinary.Name p S₀) n}
    {x : Depot F} {s : S ⊆ S₀} {d₁ d₂ : ↥S₀} {m : Fin n}
    {b : Mem ℕ} {live : Mem Bool} {C : Finset (Fin n)}

def widen (s : S ⊆ S₀) (i : ↥S) : ↥S₀ := ⟨i.val,s i.property⟩
def unit (a : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀) (i : ↥S) :=
  Units a (widen s i)
def port (a : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀) (i : ↥S) :=
  gate a (widen s i)
def price (a : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀) (x : Depot F) (i : ↥S) :=
  x.1.1.2 (unit a s i).val

def pays (a : Reprice.Task (Ordinary.Name p S₀) n) (R : Hubs D H)
    (P : H → FamilyOut F (Fin n)) :=
  payable P (others R (dummyRow a)) (matrixForm D.form)

def ask (a : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀)
    (x : Depot F) (R : Hubs D H) (P : H → FamilyOut F (Fin n)) (i j : ↥S) (q : ℤ) :=
  pays a R P {unit a s i,unit a s j} (q - (price a s x i + price a s x j))

theorem swap (u : ask a s x R P i₀ j₀ q) : ask a s x R P j₀ i₀ q := by
  rwa [ask,pair_comm,add_comm]

theorem widen_inj (s : S ⊆ S₀) : Function.Injective (widen s) :=
  fun _ _ h => Subtype.ext (congrArg (fun i : ↥S₀ => i.val) h)

theorem port_inj (a : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀) :
    Function.Injective (port a s) :=
  (gate_inj a).comp (widen_inj s)

theorem unit_inj' (a : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀) :
    Function.Injective (unit a s) :=
  (unit_inj a).comp (widen_inj s)

theorem mates (a : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀) (i : ↥S) :
    mate a (port a s i) = unit a s i :=
  mate_gate _ _

theorem marked (a : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀) (i : ↥S) :
    dummyRow a (port a s i) := ⟨_,rfl⟩

/-- The dead singleton rows remain in physical memory as isolated pairs. -/
structure Mounted (a : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀)
    (x : Depot F) (R : Hubs D H) (P : H → FamilyOut F (Fin n)) : Prop where
  stack : Stacked R (Branched.start x 0) P
  aux : Auxiliary R P (dummyRow a) (mate a) (evalAt n x.1.1.2) (Front.paint n (Branched.start x 0).1.1)
  bij : Function.Injective R.tip
  pins : Pins (dummyRow a) (mate a) (gate a) x.1.2
  quiet : ∀ j : Fin n, dummyRow a j → x.1.1.2 j.val = 0
  flat : ∀ i ∈ protectedAxes (dummyRow a) (mate a), (x.2 i.val).1 = 0
  dead : ∀ d : ↥S₀, d.val ∉ S → ∀ j, D.B (Units a d) j = 0

namespace Mounted
variable (v : Mounted a s x R P)
include v

theorem length : x.1.1.1.1.1 = n := v.stack.root.data.length

theorem slot (i : ↥S) : x.1.2 i.val.val = (unit a s i).val :=
  (v.pins.slot (widen s i)).trans (congrArg Fin.val (mate_gate _ _))

theorem free (i : ↥S) : ¬dummyRow a (unit a s i) := by
  rw [← mates]
  exact v.aux.free (marked _ _ _)

theorem cost (i : ↥S) : duty (evalAt n x.1.1.2) (mate a) (port a s i) = price a s x i := by
  rw [duty,mates,evalAt,evalAt,v.quiet _ (marked _ _ _),add_zero]
  rfl

theorem paying (e : d₁ ≠ d₂) (u : pays a R P {Units a d₁,Units a d₂} q) :
    d₁.val ∈ S := by
  by_contra k
  have l : D.B (Units a d₁) = 0 := funext (v.dead _ k)
  obtain ⟨y,_,w⟩ := (payable_pair (fun m => e (unit_inj a m)) (matrixForm D.form)).mp u
  apply w
  rw [residualTest,basisElt,Form.expand,dual_axis,l,map_zero,map_zero,LinearMap.zero_apply,
    add_zero,map_mul,vac_gen,zero_mul]

theorem live_fee (m) (u : dummyRow a m) (b : fees R P (axis F m) q) :
    ∃ i : ↥S, port a s i = m ∧ height (ask a s x R P) i q := by
  obtain ⟨k,g,d,w,f,e⟩ := (v.aux.tariff u).mp b
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := g
  have t : i ≠ j := mt (congrArg (gate a)) d
  rw [mate_gate,mate_gate] at f
  let p : ↥S := ⟨i.val,v.paying t f⟩
  let p' : ↥S := ⟨j.val,v.paying t.symm (by rw [pair_comm];exact f)⟩
  refine ⟨p,rfl,p',fun z => d (congrArg (port a s) z),?_⟩
  change q = duty _ _ (port a s p) + (duty _ _ (port a s p') + w) at e
  rw [v.cost,v.cost] at e
  rw [ask,show q - (price a s x p + price a s x p') = w by omega]
  exact f

theorem fee (i : ↥S) :
    fees R P (axis F (port a s i)) q ↔ height (ask a s x R P) i q := by
  constructor
  · intro u
    obtain ⟨j,e,h⟩ := v.live_fee _ (marked _ _ _) u
    rwa [port_inj a s e] at h
  rintro ⟨j,d,u⟩
  apply (v.aux.tariff (marked a s i)).mpr
  refine ⟨port a s j,marked _ _ _,(fun m => d (port_inj a s m)),
    q - (price a s x i + price a s x j),?_,?_⟩
  · rw [mates,mates]
    exact u
  rw [v.cost,v.cost]
  omega

theorem floor (d : i₀ ≠ j₀) (h : ask a s x R P i₀ j₀ q) : 0 ≤ q ∧ q % 2 = 0 := by
  have b := (v.fee i₀).mpr ⟨_,d,h⟩
  exact ⟨v.stack.fee_floor ((zero_add _).trans (v.quiet _ (marked _ _ _))) b,v.stack.fee_even b⟩

end Mounted
end NR15.Flag.Stroke
