import NR15.Contact.OutPay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}

variable {y : Branched.Sheet F} {e : Fin (size (sent y)) ↪ Fin n}

namespace Port

variable (b : Port y a J K T C e)
include b

theorem count_rows : count (leafBits n y.2.2) ≤ y.1.1.1.1.1.2 := by
  let f : {i : Fin n // leafBits n y.2.2 i = true} → Fin y.1.1.1.1.1.2 :=
    fun i => ⟨i.val.val,(b.colors _).mp i.property⟩
  have q : Function.Injective f := fun i j z =>
    Subtype.ext (Fin.ext (congrArg (fun k : Fin y.1.1.1.1.1.2 => k.val) z))
  simpa only [count,Fintype.card_fin] using Fintype.card_le_of_injective _ q

theorem costs {h g : ℕ} (u : Aux.Stored (readable n y.2.2) y.1.1.1.1.1.2 Z π)
    (q : Aux.Supported π Z (Set.range a.leg \ a.domain (J ∆ K) T))
    (v : 2*(y.1.1.1.1.1.2 + Aux.height π) ≤ h*h) (p₀ : 0 < h)
    (l : h+(2*#(J ∆ K) + #(S \ T)) ≤ g) (j : 0 < p) :
    Room (feed y,π) h g := by
  have v₀ := b.count_rows
  have t : 0 < n := (a.leg (⟨0,j⟩,false)).val.zero_le.trans_lt (Fin.isLt _)
  apply (b.prepare u q).room p₀ (by omega) (by omega)
  rwa [used_count b]

end Port

theorem space {g H : ℕ} {Z₀ : ℕ → Fin z.1.1.1.1.1 → F} (c : Masks u K T)
    (a₀ : Branched.Full A w L J S l (z,x,v) d₀) (a : Still z x)
    (t : Tight A w L J S K T)
    (u₀ : Aux.Stored (readable z.1.1.1.1.1 x) z.1.1.1.1.2 Z₀ π)
    (v₀ : 2*(z.1.1.1.1.2 + Aux.height π) ≤ H*H) (p₀ : 0 < H)
    (j : 0 < p) (d : r ≤ 2*p) (l₀ : H+(2*#(J ∆ K)+#(S \ T)) ≤ g)
    (b : ∀ a : Layout p S z.1.1.1.1.1, Names a v →
      Aux.Supported π Z₀ (Set.range a.leg \ a.domain (J ∆ K) T)) :
    Limits (sheet r p z v l u x) π H g := by
  obtain ⟨a₁,B,e,m,o⟩ := ports a₀ a c t
  obtain ⟨_,r₀,w₀,_⟩ := after_press_numbered a₀ c t
  have n : 2*p ≤ z.1.1.1.1.1 := by
    simpa [Nat.mul_comm] using Fintype.card_le_of_injective a₁.leg a₁.pair
  have q : z.1.1.1.1.1 ≤ total (feed (sheet r p z v l u x),π) := by
    rw [total,o.correct.src.size];omega
  refine ⟨o.costs u₀ (b a₁ m) v₀ p₀ l₀ j,q,?_,?_,q,by omega,r₀.trans (by omega),w₀.trans q⟩
  · exact (show p ≤ z.1.1.1.1.1 by omega).trans q
  exact (d.trans n).trans q


end NR15.Contact
