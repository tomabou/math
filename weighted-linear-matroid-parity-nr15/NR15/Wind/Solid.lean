import NR15.Wind.Region

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Glue

open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Ordinary Phase Repair.Actual Repair.Actual.Forest
open Refill Restitch Packing
variable {F : Type} [Field F] [DecidableEq F] {n m a b c d k l o j₀ : ℕ}
  {x y : Refill.File F} {κ κ' : Replace.Packet F}
  {R : Fin m → Fin n → Prop} {e : Fin m ↪ Fin n}
  {i j : Fin m} {u v : Fin n} {π : Fin n → ℤ}
  {r : ℕ → Fin m → ℕ} {s : ℕ → Fin n → ℕ}
  {L : Set (Fin n)}

open NR15
open NR53.Branched.Reduce.Peel
open NR53.Wedge.Spin.Fold
open NR53.Repair.Actual.Old

structure Solid (n : ℕ) (y : Refill.File F) (b l : ℕ) : Prop where
  large : ∀ k < l, ¬ Tiny (area n y.tape (b+k))
  unique : ∀ k < l, ∀ i < l, area n y.tape (b+k) = area n y.tape (b+i) →
    (y.flags (b+k)).1 = (y.flags (b+i)).1 → b+k = b+i

theorem step_wide (h : Step x y R a b) (u₀ : Unique R)
    (z : ¬ Tiny (area m x.tape a)) : ¬ Tiny (area n y.tape b) := by
  rintro ⟨i,j,e⟩
  obtain ⟨p,d⟩ := h.onto i (show i ∈ area n y.tape b by rw [e];simp)
  obtain ⟨q,f⟩ := h.onto j (show j ∈ area n y.tape b by rw [e];simp)
  apply z
  refine ⟨p,q,?_⟩
  ext g
  have v : ∀ k, R g k → (g ∈ area m x.tape a ↔ g ∈ ({p,q}:Set (Fin m))) := by
    intro k r
    have s : g ∈ area m x.tape a ↔ k ∈ area n y.tape b := h.mask _ _ r
    simp only [s,e,Set.mem_insert_iff,Set.mem_singleton_iff,u₀ r d,u₀ r f]
  constructor
  · intro w
    obtain ⟨_,r⟩ := h.cover g w
    exact (v _ r).mp w
  intro w
  rcases Set.mem_insert_iff.mp w with rfl|g₀
  · exact (v _ d).mpr w
  have : g = q := g₀
  subst g
  exact (v _ f).mpr w

theorem step_back (h : Step x y R a b) (t : Step x y R c d)
    (u₀ : Unique R) (e : area n y.tape b = area n y.tape d)
    (g : (y.flags b).1 = (y.flags d).1) :
    area m x.tape a = area m x.tape c ∧ (x.flags a).1 = (x.flags c).1 := by
  constructor
  · ext i
    suffices s : ∀ j, R i j → (i ∈ area m x.tape a ↔ i ∈ area m x.tape c) from
      ⟨fun z => by obtain ⟨_,r⟩ := h.cover _ z; exact (s _ r).mp z,
        fun z => by obtain ⟨_,r⟩ := t.cover _ z; exact (s _ r).mpr z⟩
    intro j r
    exact (h.mask i j r).trans ((Set.ext_iff.mp e j).trans (t.mask i j r).symm)
  obtain ⟨_,_,a₁,b₁,c₁⟩ := h.pivot
  obtain ⟨_,_,a₂,b₂,c₂⟩ := t.pivot
  exact b₁.trans ((congrArg Fin.val ((u₀ a₁ a₂).mpr
    (Fin.ext (c₁.symm.trans (g.trans c₂))))).trans b₂.symm)

theorem solid [NeZero m] {ρ : Fin m → Bool}
    (h : ∀ k < l, Step x y R (a+k) (b+k))
    (u₀ : Unique R) (d : a+l ≤ x.count) (z : Wide m x.tape)
    (r : Coat.Short ρ x.tape) : Solid n y b l := by
  have p : ∀ k < l, a+k < x.tape.1 := fun _ j => (Nat.add_lt_add_left j a).trans_le d
  refine ⟨fun _ j => step_wide (h _ j) u₀ (z _ (p _ j)),?_⟩
  intro k v i w e g
  obtain ⟨d',c'⟩ := step_back (h k v) (h i w) u₀ e g
  have same : (x.tape.2.1.2 (a+k)).1 = (x.tape.2.1.2 (a+i)).1 := c'
  exact congrArg (b+·) (Nat.add_left_cancel (r _ (p k v) _ (p i w) d'
    (by rw [pin,pin,same])))

end NR53.Branched.Rescan.Renew.Glue
