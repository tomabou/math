import FastLDMI.Tier.Route.Ready

/-! # The total packet fee and the scalar equality for a tight projection -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Route
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {h i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}


def debit (s : Traverse.Entry V K) :=
  s.item.low.q s.origin +
    if s.item.hub = s.origin then -s.item.low.q s.item.hub else s.item.low.q s.item.hub

namespace Step
variable (z : Step policy x s y)
include z

theorem same_origin (u : s.frame = none) : s.origin = s.item.hub := by
  cases z with
  | openAt v =>
    obtain ⟨_,_,g⟩ := v.valid.stored v.fixed
    cases v.disk.link g with
    | packet => contradiction
    | ordinary => rfl

theorem flipped (e : V ≃ Fin m) :
    lower e s =
      flipPrice (flipPrice (x.q ∘ e.symm) {e s.origin}) {e s.item.hub} := by
  cases t : s.frame with
  | none =>
    rw [z.unchanged e t,z.same_origin t]
    ext i
    by_cases d : i = e s.item.hub <;> simp [flipPrice,d]
  | some v =>
    ext i
    by_cases d : Trial.region e s i
    · rw [z.target e t d]
      change flipPrice (flipPrice _ {e (v.collect s.item.hub).initial})
        {e s.item.hub} i = _
      rw [(z.frame t).2]
      simp only [flipPrice,z.source e t d]
    have n : i ≠ e s.origin := by
      rintro rfl
      exact d (by simp [Trial.region,z.good.origin])
    have m : i ≠ e s.item.hub := by
      rintro rfl
      exact d (Trial.localize e z.good).hub
    rw [z.away e d]
    simp [flipPrice,n,m]

theorem debit_eq (e : V ≃ Fin m) :
    debit s = (x.q ∘ e.symm) (e s.origin) +
      flipPrice (x.q ∘ e.symm) {e s.origin} (e s.item.hub) := by
  simp only [debit,flipPrice,Function.comp_apply,Equiv.symm_apply_apply,
    mem_singleton,e.injective.eq_iff,(z.inside z.good.origin).2,(z.inside z.good.hub).2]

theorem total (e : V ≃ Fin m) :
    (∑ i, lower e s i) = (∑ i, x.q (e.symm i)) - 2 * debit s := by
  rw [z.flipped e,flip_sum,flip_sum,z.debit_eq e]
  simp only [cost,sum_singleton,Function.comp_apply]
  ring

end Step

def debits (F : Jobs V K k) : ℕ → ℤ
  | 0 => 0
  | j+1 => debits F j + if h : j < k then debit (F ⟨j,h⟩) else 0

theorem debits_step (F : Jobs V K k) (α : Fin k) :
    debits F (α.val+1) = debits F α + debit (F α) := by
  rw [debits,dif_pos α.isLt]

namespace Locus
variable (z : Locus policy F)

theorem balance (e : V ≃ Fin m) (D : Finset (Fin m)) (h : t ≤ k) :
    z.budget e D t + (∑ i, z.prices e t i) =
      2 * (cost (z.prices e 0) D - debits F t) := by
  induction t with
  | zero => rw [budget,debits,score_eq]; ring
  | succ t ih =>
    let α : Fin k := ⟨t,h⟩
    have u := (z.step α).total e
    change (∑ i, lower e (F α) i) = (∑ i, z.prices e α i) - 2*debit (F α) at u
    have v := ih (Nat.le_of_succ_le h)
    rw [budget_step _ _ _ α,upper_price _ _ α,debits_step F α,fee,tax,u]
    change z.budget e D α.val + (∑ i, z.prices e α.val i) =
      2 * (cost (z.prices e 0) D - debits F α.val) at v
    omega

theorem optimal_iff (e : V ≃ Fin m) (D : Finset (Fin m)) :
    z.budget e D k = score (z.prices e k) ∅ ↔ cost (z.prices e 0) D = debits F k := by
  have t := z.balance e D (t:=k) le_rfl
  rw [score_eq,show cost (z.prices e k) ∅ = 0 by simp [cost]]
  omega

theorem optimum (e : V ≃ Fin m) (u : Balanced e F D) {B : Matrix V V K}
    (b : Alt B) (w : Respects (-(z.stage k).q) (z.stage k).q B)
    (y : Shows (rootmap z e B * graph D 0) ∅) : debits F k ≤ cost (z.prices e 0) D := by
  have h : Preserves (z.prices e k) (z.prices e k) (slide (Stream.root e B)) :=
    slide_preserves (root_alt e b) (fun i j n => w (i:=e.symm i) (j:=e.symm j) n)
  have c := (z.ceiling u (t:=k) le_rfl).map
    ((z.rotates e _).toIso.map (coord_plane _)) h
  rw [←Matrix.mul_assoc] at c
  have p := c _ y
  rw [score_eq,show cost (z.prices e k) ∅ = 0 by simp [cost]] at p
  have t := z.balance e D (t:=k) le_rfl
  omega

end Locus

end
end FastLDMI.Tier.Route
