import FastLDMI.Tier.Focus.Scan

/-! # Large visits and absence of records in small scopes -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Focus
open Polar Arbor Unroll Inventory Pulse Traverse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}
  {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Traverse.Entry V K}
  {u : Store V K} {es : List (Traverse.Entry V K)}


instance (t : Policy) (s : Traverse.Entry V K) : Decidable (big t s) := by
  unfold big; infer_instance

theorem ordinary (w : Traverse.Opened t x a b h l z) (u : ¬Wide t x h) :
    z.frame = none := by
  have d := w.disk
  obtain ⟨_,_,_,_,p,_⟩ := w.valid.accounts h
  have r := w.fixed
  cases d with
  | ordinary _ _ => rfl
  | packet _ g e => exact (u (p.redeem r g e).1).elim

theorem vacant (w : Walk t y p q es x a b) (u : s ∈ es) (n : ¬big t s) :
    s.frame = none := by
  induction w with
  | nil => contradiction
  | snoc _ g _ _ ih =>
    rcases List.mem_append.mp u with h|h
    · exact ih h
    obtain rfl := List.mem_singleton.mp h
    exact ordinary g (mt (big_write ..).mpr n)

def hits (t : Policy) (s : Traverse.Entry V K) (i : V) :=
  if big t s ∧ i ∈ s.item.scope then 1 else (0:ℕ)

theorem step (w : Traverse.Opened t x a b h l z) (s : ℤ) (v : t.limit = some s) (i : V) :
    min s (x.depth i) + (hits t (write x h l z) i : ℤ) ≤
      min s ((descend x h l z).depth i) := by
  simp only [hits,big_write,write,Unroll.emit,Unroll.mem_covers,descend]
  have p := w.positive
  split
  next u =>
    have k := w.allowed ((big_write ..).mp u.1) s v
    rw [← w.valid.equal i h (u.2.trans w.fixed.symm)] at k
    rw [if_pos u.2]
    omega
  split <;> omega

theorem visits (w : Walk t y p q es x a b) (s : ℤ) (v : t.limit = some s) (i : V) :
    min s (x.depth i) + ((es.map (fun j => hits t j i)).sum : ℤ) ≤
      min s (y.depth i) := by
  induction w with
  | nil => simp
  | snoc _ g _ _ ih =>
    have p := step g s v i
    rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    omega

theorem height (w : Walk t y p q es x a b) {H : ℕ}
    (v : t.limit = some H) (i : V) : (es.map (fun j => hits t j i)).sum ≤ H := by
  have w₁ := visits w _ v i
  have t₁ := w.top.nonneg i
  omega


end
end FastLDMI.Tier.Focus
