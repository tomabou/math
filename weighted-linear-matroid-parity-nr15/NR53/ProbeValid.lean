import NR53.CapInspect
import NR53.CommonProbe
import NR53.PricedMove

/-! Form the trial tree with a supplied integer cap. The cap is a query value, independent of the absolute prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
  {H : Type} [Fintype H] {D₀ : Skew.Family F (Fin n) (Ordinary.Name p S)}
  {R : Skew.Hubs D₀ H} {e : LocalAxes J S ≃ Fin m}
  {place : Ordinary.End p S → Fin n} {g : Fin n → Prop}
  {x : Front.PricedData F} {d : Mem ℕ}
variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Ordinary.Key F}

section

def planTo (x : Request) (M : ℕ) : Plan :=
  let m := x.1.1
  let t := x.2.2.1
  let g := graph m t
  let s := rules g m t.1 x.2.2.2
  let b := bounds g t M s.2
  ((M,s.1),g,s.2,b,shift m t g b)

def stopped (y : Plan) :=
  NR53.flagged y.2.1.1 (fun i => y.2.2.1 i && decide (y.2.2.2.1 i < y.1.1))

def tryWidth (r : Request) (z : Ordinary.Key F) (M : ℕ) :=
  let y := planTo r M
  let a := feeds r y z.1 z.2
  !(stopped y || Ordinary.exceeds a.1 a.2.1 a.2.2 M r.2.2.2)

namespace ForSet
variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Y" => planTo X M

omit [DecidableEq F] in
theorem unblocked :
    stopped Y = false ↔ ∀ i ∈ G.pick S, M ≤ testBounds m t M w i.val := by
  simp only [← Bool.not_eq_true,stopped,NR53.flagged_iff,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h i q
    exact le_of_not_gt (fun l => h ⟨i.val,i.isLt,(b.pick_eq v i).mpr q,l⟩)
  · rintro h ⟨i,l,q,u⟩
    let j : Fin (count t+1) := ⟨i,l⟩
    exact (not_lt.mpr (h j ((b.pick_eq v j).mp q))) u

omit [DecidableEq F] in
theorem price_to (i : Fin m) :
    (readTree m t).price i - (uplift m Y i.val:ℤ) =
      (Ordinary.shift (readTree m Y.2.2.2.2) M).price i := by
  have c := b.motion (testBounds m t M w)
  rw [show readTree m Y.2.2.2.2 = _ from c,uplift,tab_in _ _ i.isLt]
  have y : Y.2.1.2.1 i.val = (G.site i).val := (b.seat i).symm
  rw [y]
  have l := (b.capped v M).valid (G.site i)
  change (readTree m t).price i - ((M-testBounds m t M w (G.site i).val:ℕ):ℤ) =
    (readTree m t).price i + testBounds m t M w (G.site i).val - M
  omega

end ForSet

end

/-! The capped test agrees with all common-width constraints, including singular or empty candidate blocks. The tested prices need not be feasible. -/
namespace ForSet
variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)

include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Y" => planTo X M

theorem width_iff (u : Ordinary.Presents A J S W D key)
    (h : Feasible A W D J S) (lim : G.Maxima A W D J S f) :
    tryWidth X key M = true ↔ ∀ i ∈ G.pick S, M ≤ f i := by
  obtain ⟨B,n,N,R,e,l,j,s,q,z⟩ := u
  have y := q.adjust (L':=Ordinary.shift (readTree m Y.2.2.2.2) M)
    v z (fun i => b.price_to (p:=p) (a:=a) v i.val)
  have g := y.exceeds_iff z ((s _ _).mpr h.basis) v
  let c := testBounds m t M w
  have t : readTree m Y.2.2.2.2 = G.move D (fun k => c k.val) := b.motion c
  rw [t] at g
  unfold tryWidth
  rw [Bool.not_eq_true',Bool.or_eq_false_iff,b.unblocked v,← Bool.not_eq_true]
  rw [lim.common_test b.fits h (b.capped v M)]
  apply and_congr_right
  intro _
  apply not_congr
  simp only [Augment,s] at g ⊢
  exact g

theorem threshold (u : Ordinary.Presents A J S W D key)
    (h : Feasible A W D J S) (lim : G.Maxima A W D J S f)
    {j} (y : j ∈ G.pick S) (l : ∀ i ∈ G.pick S, f j ≤ f i) :
    tryWidth X key M = true ↔ M ≤ f j := by
  rw [b.width_iff v u h lim]
  exact ⟨fun q => q _ y,fun z i m => z.trans (l i m)⟩

end ForSet

end NR53.Forest
