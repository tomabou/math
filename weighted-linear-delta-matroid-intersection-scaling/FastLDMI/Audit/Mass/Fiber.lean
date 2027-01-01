import FastLDMI.Tier.Stored
import FastLDMI.Tier.Rewrite.Tally

/-! # Charge balance of a component, including sealed ones

The excess is identically zero on singletons. Summing it over all
coordinates will therefore leave only the ordinary prices and the
known offset of the contracted representation. -/

open Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Polar Arbor Tier
noncomputable section
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 2600

variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Book V K} {C : V → Prop} {h : V} {q r : V → ℤ}
    {Y : Bin V K} {L M : Polar.Change V K} {x : Store V K}
    {l : ℤ} {f : V → K} {b : Disk V K} {v : Twig V K}

def excess (P : Book V K) (q : V → ℤ) (i : V) :=
  q i + 2 * P.offset i - (if P.mate i = i then q i else P.pay i)

def Balanced (P : Book V K) (C : V → Prop) (q : V → ℤ) : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    ∑ i, excess P q (e i) ≤ 0

theorem combine (m : V → V) (a : ∀ i, C i → Balanced P (region C m (m i)) q) :
    Balanced P C q := by
  intro U _ _ e u
  rw [←Fintype.sum_fiberwise (m ∘ e)]
  apply sum_nonpos
  intro j _
  cases isEmpty_or_nonempty {i : U // (m ∘ e) i = j} with
  | inl z => exact sum_nonpos (fun i _ => (z.false i).elim)
  | inr z =>
    obtain ⟨⟨i,h⟩⟩ := z
    have b : Balanced P (region C m j) q := by
      rw [←h]
      exact a (e i) (u.mem i)
    exact b (u.fiber m j)

omit [Fintype V] in
theorem point {X A : Matrix V V K} (a : Tier.Atom P Y C M X A)
    (c : OrdinaryPoint (P.plain X) C h A) : Balanced P C q := by
  intro U _ _ e u
  apply sum_nonpos
  intro i _
  have b := u.mem i
  have t := (c.singleton _).mp b
  have n : P.mate (e i) = e i := by rw [t]; exact c.fixed
  simp [excess,a.zero _ b,n]

omit [Fintype V] in
theorem pair {X A R J : Matrix V V K} (a : Tier.Atom P Y C M X A)
    (c : Pair (P.plain X) C h q A R J) : Balanced P C q := by
  intro U _ _ e u
  have pair : ∀ i, C i ↔ i = h ∨ i = P.mate h := c.two
  have v : h ≠ P.mate h := c.ne
  have z : P.mate (P.mate h) = h := c.returnTo
  have b : q h + q (P.mate h) = P.pay h + P.pay (P.mate h) := c.amount
  have s : univ.image e = {h,P.mate h} := by
    ext i
    rw [mem_image,mem_insert,mem_singleton,← pair]
    exact ⟨fun ⟨j,_,r⟩ => r ▸ u.mem j,fun w => by
      obtain ⟨j,g⟩ := u.fill i w
      exact ⟨j,mem_univ _,g⟩⟩
  have i := a.zero h ((pair _).mpr (Or.inl rfl))
  have j := a.zero (P.mate h) ((pair _).mpr (Or.inr rfl))
  rw [← sum_image u.inj.injOn,s,sum_pair v]
  simp only [excess,z,if_neg v.symm,if_neg v,i,j]
  omega

end
end FastLDMI.Audit.Mass
