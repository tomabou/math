import Rank2.Catch.Order
/-! Direct each equation from its assigned position. A zero constraint
becomes a self-loop with zero multiplier. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

namespace Chase
open Finset
open scoped Classical
variable {σ : Equiv.Perm (Line m)} {u₀ : Cover m}


def dest (o : Policy m) (i : T) : T :=
  if o.ends.link then if i = o.ends.l then o.ends.r else o.ends.l else i

def coeff (o : Policy m) (i : T) (c : K) := if i = o.ends.l then c else c⁻¹

def next (u : Cover m) (i : T) : T := match u.recs (pick u i) with
  | none => i
  | some o => dest o i

def step (l : Log m K) (i : T) :=
  let j := pick l.page i
  match l.recs j with
  | none => (0:K)
  | some o => coeff o i (l.raw j)

theorem flip (h : e = o.ends.l ∨ e = o.ends.r ∧ o.ends.link = true)
    (hc : o.ends.link = true ↔ c ≠ 0) :
    v e = coeff o e c * v (dest o e) ↔ (o.ends.eqn c).Holds v := by
  change _ ↔ v o.ends.l = c * v o.ends.r
  by_cases he : e = o.ends.l
  · by_cases hn : o.ends.link = true
    · simp [dest,coeff,he,hn]
    have hz := not_not.mp (mt hc.mpr hn)
    simp [dest,coeff,he,hz]
  obtain ⟨hr,ht⟩ := h.resolve_left he
  rw [coeff,ite_eq_right he,dest,ite_eq_left ht,ite_eq_right he,hr]
  exact ⟨fun h => by rw [h,mul_inv_cancel_left₀ (hc.mp ht)],
    fun h => by rw [h,inv_mul_cancel_left₀ (hc.mp ht)]⟩

theorem located (hl : l.Sound g h) (h₀ : e ∉ l.flat.live) :
    ∃ o, l.recs (pick l.page e) = some o := by
  have hp := picked hl e
  change (match l.recs (pick l.page e) with
    | none => e = pick l.page e
    | some o => e = o.ends.l ∨ e = o.ends.r ∧ o.ends.link = true) at hp
  cases he : l.recs (pick l.page e) with
  | some o => exact ⟨o,rfl⟩
  | none =>
    rw [he] at hp
    have hx : e = pick l.page e := hp
    exact (h₀ (hx.symm ▸ (mem_filter.mp ((hl.slots _).mp he)).1)).elim

theorem meaning (hl : l.Sound g h) (v : T → K) (e : T) :
    v e = step l e * v (next l.page e) ↔ (pins l *ᵥ v) (pick l.page e) = 0 := by
  have hp := picked hl e
  change (match l.recs (pick l.page e) with
    | none => e = pick l.page e
    | some o => e = o.ends.l ∨ e = o.ends.r ∧ o.ends.link = true) at hp
  unfold step next
  change (v e = (match l.recs (pick l.page e) with
     | none => (0:K)
     | some o => coeff o e (l.raw (pick l.page e))) *
    v (match l.recs (pick l.page e) with
     | none => e
     | some o => dest o e)) ↔ _
  cases he : l.recs (pick l.page e) with
  | none =>
    rw [he] at hp
    have he' : e = pick l.page e := hp
    rw [pinned he,zero_mul,←he']
  | some o =>
    rw [he] at hp
    rw [violation he]
    exact flip hp (hl.link _ _ he)

theorem all_next (hl : l.Sound g h) (h₀ : e ∉ l.flat.live) :
    next l.page e ∉ l.flat.live := by
  obtain ⟨o,ho⟩ := located hl h₀
  by_cases h : o.ends.link = true
  · have hn : step l e ≠ 0 := by
      simp only [step,ho,coeff]
      split
      · exact (hl.link _ _ ho).mp h
      exact inv_ne_zero ((hl.link _ _ ho).mp h)
    intro ht
    let v := l.flat.axis (l.flat.root (next l.page e))
    have hv := (hl.rep _).mp (hl.valid.axis (l.flat.root (next l.page e)))
    have hh := (meaning hl v e).mpr ((violation ho v).mpr (hv _ _ ho))
    have he : v e = 0 := by simp [v,Flat.axis,hl.valid.dead h₀]
    rw [he,show v (next l.page e) = _ from Flat.axis_self _ _] at hh
    exact mul_ne_zero hn ((hl.valid.nz _).mpr ht) hh.symm
  have ho' : l.page.recs (pick l.page e) = some o := ho
  simpa [next,ho',dest,h] using h₀

end Chase
end Rank2.Local

