import NR15.Tier.ArRender
import NR15.Tier.RaLines
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
local notation "fin" => Runs.tip D
local notation "stamp" => level n κ
local notation "markedAt" => Reel.flagged κ μ
local notation "wt" => lengthAt (Γ)
local notation "costOf" => beginAt (Γ)
local notation "price0" => localAt (Γ) P

variable {L : Layers}
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


open NR15.Filtered NR53.Skew
def indexOf (L : Layers) (t : ℕ) : ℕ :=
  if h : ∃ k < L.1, start L k ≤ t ∧ t ≤ stop L k then h.choose else 0

/-- The product down an interval with a fixed pivot needs a single
addition of columns. -/
theorem constant_prod (A : ℕ → Prop) [DecidablePred A] (o : ℕ)
    (s : ∀ t < o, A t → tip t = i)
    (h : ∀ t < o, A t → Old.delta n κ t i = 0) :
    chain (Reel.step n κ) A o =
      changeAt i (∑ t ∈ range o, if A t then Old.delta n κ t else 0) := by
  induction o with
  | zero => simp
  | succ o ih =>
    have g := ih (fun t b => s _ (Nat.lt_succ_of_lt b)) (fun t b => h _ (Nat.lt_succ_of_lt b))
    rw [sum_range_succ]
    by_cases v : A o
    · rw [taken v,ite_eq_left v,g,Reel.step,s _ (by omega) v,change_comp _ _ (h _ (by omega) v)]
    rw [skipped v,ite_eq_right v,add_zero,g]

local notation "loc" => address n L p₀

namespace Layered
variable (z₀ : Layered κ D μ q L) (h : Given n d N H Q κ D p₀ μ m)
include z₀ h

theorem found (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k) : indexOf L t = k := by
  have u : ∃ j < L.1, lo₀ j ≤ t ∧ t ≤ hi₀ j := ⟨k,w,a,b⟩
  rw [indexOf,dite_eq_left u]
  obtain ⟨d,v,r⟩ := u.choose_spec
  rcases lt_trichotomy u.choose k with y|y|y
  · exact ((z₀.ordered h y w).not_ge (a.trans r)).elim
  · exact y
  exact ((z₀.ordered h y d).not_ge (v.trans b)).elim

theorem interval (w : k < L.1) (u : t < κ.1) :
    ActiveAt κ μ q t ∧ indexOf L t = k ↔ lo₀ k ≤ t ∧ t ≤ hi₀ k := by
  constructor
  · rintro ⟨g,r⟩
    obtain ⟨v,b,x,y⟩ := z₀.covers h u g
    have e := (z₀.found h b x y).symm.trans r
    exact e ▸ And.intro x y
  rintro ⟨e,p⟩
  exact ⟨((z₀.exact _ w _).mp ⟨e,p⟩).2.2,z₀.found h w e p⟩

theorem pin (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k) :
    tip t = tip (hi₀ k) := (z₀.intervals h w a b le_rfl).1

theorem datum (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k)
    (u : i ≠ tip (hi₀ k)) : u₁ t i = κ.2.2 t i.val := by
  have e : (Γ).col t i = κ.2.2 t i.val := rectangle_in _ (b.trans_lt (z₀.bound h w)) i.isLt
  rw [Old.delta,offset,z₀.pin h w a b,e]
  simp [axis,Ne.symm u]

theorem located (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k)
    (u : u₁ t i ≠ 0) : loc k i.val = t := by
  have r := z₀.pin h w a b
  have e := b.trans_lt (z₀.bound h w)
  have s : i ≠ tip t := fun m => u (by rw [m];exact (h.proper e).diag)
  obtain ⟨x,y,_⟩ := (z₀.exact k w _).mp ⟨a,b⟩
  have v : i.val ≠ point κ t := by rw [h.axis e]; exact fun e => s (Fin.ext e)
  have d := h.sound.tracks (src k) (z₀.source _ w) t x y i.val
    (i.isLt.trans_eq h.sound.width.symm) v
    ((z₀.datum h w a b (by rwa [← r])).symm.trans_ne u)
  change p₀ (src k * κ.2.1.1 + i.val) = t at d
  exact (show κ.2.1.1 = n from h.sound.width) ▸ d

theorem vector (w : k < L.1) :
    (∑ t ∈ range κ.1, if ActiveAt κ μ q t ∧ indexOf L t = k then u₁ t else 0) = u₂ k := by
  funext i
  rw [Finset.sum_apply]
  have vanishing (t) (g : t ∈ range κ.1) (r : t ≠ loc k i.val) :
      (if ActiveAt κ μ q t ∧ indexOf L t = k then u₁ t else 0) i = 0 := by
    by_cases f : ActiveAt κ μ q t ∧ indexOf L t = k
    · rw [ite_eq_left f]
      obtain ⟨a,b⟩ := (z₀.interval h w (mem_range.mp g)).mp f
      exact Classical.byContradiction (fun u => r (z₀.located h w a b u).symm)
    rw [ite_eq_right f]
    rfl
  by_cases r : lo₀ k ≤ loc k i.val ∧ loc k i.val ≤ hi₀ k
  · have b := r.2.trans_lt (z₀.bound h w)
    rw [sum_eq_single_of_mem _ (mem_range.mpr b) vanishing,
      ite_eq_left ((z₀.interval h w b).mpr r)]
    by_cases j : i = tip (hi₀ k)
    · subst i
      have v := (h.proper b).diag
      rw [z₀.pin h w r.1 r.2] at v
      have q := (z₀.proper h w).diag
      rw [pivot w] at q
      exact v.trans q.symm
    rw [z₀.source_eq h w _ j,ite_eq_left r]
    exact z₀.datum h w r.1 r.2 j
  have y : u₂ k i = 0 := by
    by_contra b
    obtain ⟨a,c,_⟩ := z₀.present h w b
    exact r ⟨a,c⟩
  rw [y]
  apply sum_eq_zero
  intro t g
  by_cases a : t = loc k i.val
  · subst t
    rw [ite_eq_right (fun e => r ((z₀.interval h w (mem_range.mp g)).mp e))]
    rfl
  exact vanishing t g a

end Layered
end NR15.Hull

