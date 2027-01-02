import NR15.Frost.Start
import NR15.Snow.Drawer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Snow


open NR53 NR53.Front NR53.Phys NR53.Phys.Uncut NR53.Branched
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR53.Branched.Rescan.Renew NR53.Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {n k d : ℕ}
  {m j Q : I → ℕ} {o : I → Raise.Done F} {l : I → Mem ℕ}
  {V : I → Grid F} {U : I → ℝ} {out : Raise.Done F} {t : ℝ}

open NR53.Repair NR53.Wedge
variable {z z' : Cabinet F} {g : Fin n → Fin n} {K : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {G : Grid F} {labels : Mem ℕ}


theorem painted (n : ℕ) (z : Cabinet F) :
    Frost.Painted (Repair.printed z).1.2 (Branched.signs (shade n z)) := by
  rw [row_bits]
  intro i j t p
  by_contra f
  simp [Branched.signs,rowBits,p,f] at t

theorem initial (r : Roots g (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (d₀ : (Repair.printed z).1.2 = d) (t : Handoff.Table d n K G) :
    Frost.Frozen d (piles n z) (currentPin n z) (fun i => (z.2 i.val).2.1) G := by
  intro i
  obtain ⟨P,s⟩ := r.shelves _ (r.fixed i)
  have p := painted n z
  rw [d₀] at p
  exact Frost.initial s p (fun j _ => r.valid j) (r.trees _ (r.fixed i))
    (C:=K) (fun _ _ _ _ => rfl) (fun j _ b l _ => t _ _ b l.isLt) (Frost.faithful r.inject)

theorem shadow (w : (Repair.printed z).1.1 = n)
    (r : Roots g (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (d₀ : (Repair.printed z).1.2 = d) (t : Handoff.Table d n K G)
    (h : Frost.last z = fun _ => 0) (b : ∀ i, n ≤ i → (z.2 i).2.1 = 0) :
    Frost.Snapshot z (Frost.embed (Uncut.thin z) (Journal.levels n (Uncut.thin z),G)) := by
  have q (i : Fin n) : Journal.levels n (Uncut.thin z) i.val = (z.2 i.val).2.1 :=
    tab_in _ _ i.isLt
  refine ⟨h,rfl,rfl,rfl,?_,?_⟩
  · intro m e
    have a := w.symm.trans e
    clear e
    subst m
    change Frost.Frozen _ _ _ (fun i : Fin n => Journal.levels n (Uncut.thin z) i.val) G
    rw [funext q,d₀]
    exact initial r d₀ t
  intro i
  refine ⟨rfl,fun k e g => ?_⟩
  by_cases p : i < n
  · change Journal.levels n (Uncut.thin z) i ≤ k at e
    exact (not_lt_of_ge ((q ⟨i,p⟩).symm.le.trans e) g).elim
  rw [b i (by omega)] at g;omega


end NR15.Snow
