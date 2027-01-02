import NR15.Flag.RotorOrder

/-! Pass from the local terminal conditions to a complete
journal. No stage need be enumerated twice to recover an order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Rotor
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h a b w u v r t o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type*} {T : ι → ℝ}
    {U V : Bundle.Packet}

variable {x y : Reel F} {z : Params} {G : Grid F}

variable {A : Mem (Frame F)} {X Y : Mem Bundle.Packet}
    {s d q : ℕ → ℕ} {Z : ℕ → Finset ℕ}


structure Sized (x : Reel F) (z : Params) (n r : ℕ) : Prop where
  probes : Set.InjOn z.1.2 (range z.1.1)
  cap : 0 < z.2.1
  depth : 6 * x.1 ≤ z.2.1
  width : r ≤ n
  queries : z.1.1 ≤ n
  limited : min z.1.1 r ≤ z.2.1 * z.2.1

def Sound.fit (p : Sound x r) (u : Sized x z n r) : Debt.Fit (book x z) n r where
  census := p.census u.probes
  shape := by
    refine ⟨u.cap,u.depth,?_,u.width,u.queries,u.limited⟩
    intro i h
    rw [Rotor.listed h]
    exact p.bounded.short (X:=trial x z) h
  period := p.bounded.toPreserves.period (X:=trial x z)
  few := (p.bounded.permit (X:=trial x z) u.probes).few

structure Aligned (e : Bool) (x : Reel F) (X Y : Mem Bundle.Packet)
    (s d q : ℕ → ℕ) (Z : ℕ → Finset ℕ) : Prop where
  step : ∀ t < x.1, Law (x.2 t) (X t) (Y t) e (d t) (q t)
  rising : ∀ i j, i < j → j < x.1 → d i ≤ s j
  order : ∀ t < x.1, s t ≤ d t
  old : ∀ t < x.1, ∀ i j, located (X t) e i j → i < s t →
    0 < t ∧ located (Y (t-1)) e i j ∧ Bundle.price (X t) j = Bundle.price (Y (t-1)) j
  new : ∀ t < x.1, ∀ i j, located (X t) e i j → s t ≤ i → i ∈ Z t

namespace Aligned
variable (c : Aligned e x X Y s d q Z)
include c
theorem aligned : Pipe.Coherent e x.1 (actions x).2 X Y s d q Z :=
  ⟨fun t h => (c.step t h).pass,fun t h => (c.step t h).bill,c.rising,c.order,
   fun t h i j a b => (c.old t h i j a b).imp_right And.left,c.new⟩

theorem up (p : t+1 < x.1) (u : Script.marked (x.2 t).1 i)
    (v : Script.marked (x.2 (t+1)).1 i) :
    ∃ j, located (Y t) e i j ∧ rate (x.2 (t+1)) i = Bundle.price (Y t) j := by
  have b := c.step t (by omega)
  have l := ((b.pass.after i u).2).trans_le (c.rising t _ (by omega) p)
  have a := c.step _ p
  obtain ⟨j,m⟩ := mem_pool.mp (a.pass.before _ v)
  obtain ⟨_,r,w⟩ := c.old _ p i j m l
  exact ⟨j,r,(a.old _ _ v m).trans w⟩

theorem sound (p : Pipe.amount x.1 q Z ≤ r) : Sound x r := by
  have b : 0 + (actions x).1 ≤ x.1 := by simp [actions]
  refine ⟨Pipe.compact c.aligned b (fun i _ => by simp [actions])
      (fun i h => (c.step i h).fresh) p,?_,fun i h => (c.step i h).sorted,?_⟩
  · intro t h i j x₁ y₁ x₂ y₂ e
    obtain ⟨d₀,m⟩ := (c.step t (by omega)).output
    obtain ⟨k,u,p⟩ := c.up h x₁ x₂
    obtain ⟨l,v,q⟩ := c.up h y₁ y₂
    rw [m _ _ x₁ u,m _ _ y₁ v] at e
    rw [p,q]
    exact le_of_add_le_add_right e
  have a : (∑ i ∈ range x.1, q i) ≤ r := (sum_le_sum (fun _ _ => Nat.le_add_left _ _)).trans p
  have u : (∑ i ∈ range x.1, (q i:ℝ)) ≤ r := by exact_mod_cast a
  exact (sum_le_sum fun i h => (c.step i (mem_range.mp h)).effort).trans u

end Aligned
end NR15.Flag.Rotor

