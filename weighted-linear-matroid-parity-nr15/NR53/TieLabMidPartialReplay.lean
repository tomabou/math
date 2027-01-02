import NR53.TieLabMidTerminal
import NR53.TieLabExchange

/-! The linear transfer of an empty exchange is valid on a forest occupying only a subset of axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Retie
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}
open Old
variable {B E A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {A H : Form F (Fin n → F)} {T₁ : FamilyOut F (Fin n)} {q : Fin n → ℤ}
  {Z : List (Fin n)} {ρ : Wedge.Spin.Session F (Fin n)}

theorem give_part (v : Built r β π p (Branched.signs color) T A₀)
    (f : Shifted β π p (Branched.signs color) T A₀ 0 0 1 [] q T₁ A₁ B E Z)
    (h : Legal p (Branched.signs color) A) :
    Between color p q (mat A₀) (mat A₁) (dual (mat (rootStage A B Z []))) := by
  let R := rootStage A B Z []
  have c : Link Set.univ A₀ A₁ B [] Z := 
    ⟨f.link.old.more (Set.subset_univ _),f.link.fresh.more (Set.subset_univ _),
      fun _ _ => Set.mem_univ _,f.link.nodup,f.link.equation⟩
  have d : R 1 = 1 := by
    have z := stage_apply c A 1
    rw [f.build.confined.one,v.confined.one,Form.one] at z
    exact z
  have u := rootStage_spin A f.step.spin Z []
  have k : Pulls (dual (mat R)) (mat A₁) (mat A₀) := by
    intro x
    rw [dual_apply]
    have t := stage_apply c A (gen F x)
    rw [f.build.axis,v.axis,Form.atom] at t
    change (vac (R 1))⁻¹ • firstVec (R (gen F (mat A₁ x))) = _
    rw [d,map_one,inv_one,one_smul,show R (gen F (mat A₁ x)) = _ from t,first_atom]
  have a := f.root_filter h (List.nodup_nil (α:=Fin n)) (by simp)
    (by simp [weight]) (by simp [weight])
  rw [List.append_nil,twist_nil,twist_nil] at a
  refine ⟨dual_unit (mat_bij u (vac_ne d)).1,k,?_,?_⟩
  · intro i j x
    rw [dual_coefficient] at x
    exact (a.transfer i j x).1
  intro i j x
  rw [dual_coefficient] at x
  have w := (a.transfer i j x).2
  cases b : color i <;> cases t : color j <;> simp [Branched.signs,b,t] at w ⊢

/-! The exchange preserves every price outside that subset and performs one ordered pass within it. -/
theorem move_part (z : Taped (ReadyAt ρ ∅) r 0 β π p (Branched.signs color) T A₀)
    (init : ρ.Start ∅ 0 β.zone π)
    (l : Legal p (Branched.signs color) A) :
    ∃ q T₁ A₁ H D, Between color p q (mat A₀) (mat A₁) D ∧
      Legal q (Branched.signs color) H ∧
      Taped (WrittenAt ρ) true 0 β π q (Branched.signs color) T₁ A₁ ∧
      forestForm H A₁ = forestForm A A₀ ∧
      ∀ i ∉ β.zone, q i = p i := by
  have nd : ([] : List (Fin n)).Nodup := List.nodup_nil
  have x : (1 : Ext F (Fin n → F)) = A₀ (Wedge.term F ([] : List (Fin n)).reverse) :=
    z.built.confined.one.symm
  obtain ⟨_,f⟩ := (z.built.reads 0 0 1).mpr ⟨[],blank_pick β,by simp [weight],by simp [weight],x⟩
  have v : vac (A.C (Wedge.term F ([] : List (Fin n)).reverse * 1)) ≠ 0 := by
    change vac (A.C (1*1)) ≠ 0
    rw [one_mul,Form.one,map_one]
    exact one_ne_zero
  obtain ⟨Z,q,T₁,A₁,H,e,d,_,_⟩ :=
    z.exchange (sign_odd _) l nd (by simp) f (by simp [weight]) v
      ⟨[],nd,fun i => by simp,x⟩ init
  obtain ⟨B,E,W,g,_⟩ := e.shifted
  have y : Z = [] := List.Perm.eq_nil (g.selected nd x)
  subst Z
  have h := e.legal
  rw [List.append_nil,twist_nil,twist_nil] at h
  rw [List.append_nil,twist_nil,twist_nil,twist_nil] at d
  exact ⟨_,_,_,_,_,give_part z.built g l,h,d,same_raw z.built e,g.zone⟩

/-! The normalized postorder on the ordinary pairs needs no fictitious pairs for the protected axes. -/
theorem replay_part (h : Kept (orderTag n κ).Known r 0 β π p (Branched.signs color) T A₀)
    (size : κ.1 = β.nodes) (cost : ∀ i, π i = fees i.val)
    (same : β.uniform (Branched.signs color))
    (legal : Legal p (Branched.signs color) A) (blank : Blank β A) :
    ∃ q Q B H D, Between color p q (mat A₀) (mat B) D ∧
      Kept (orderTag n (next n κ fees)).Known true 0 β π q
        (Branched.signs color) Q B ∧
      Legal q (Branched.signs color) H ∧ Blank β H ∧
      forestForm H B = forestForm A A₀ ∧
      (∀ i ∉ β.zone, q i = p i) ∧
      Restitch.Played (orderTag n (next n κ fees)) β.zone π := by
  let z := job n κ fees
  let e : Fin n ≃ Fin z.width := Equiv.refl _
  have b : Postorder.Readable z e π ∅ (forestForm A A₀) :=
    ⟨fun i => (cost i).symm,fun _ => iff_of_false Bool.false_ne_true id,fun _ u => u.elim⟩
  have c : (z.archive e).Span 0 z.count β.zone := by
    have g := h.taped.span
    rw [zero_add,← size] at g
    exact g
  have d : z.shape.Sound := Postorder.sound c
  have f := h.prepare blank (b.feed d)
  obtain ⟨q,Q,B,H,D,y,l,t,m,v⟩ := move_part f (b.initial β.zone) legal
  obtain ⟨Q',A',g,u,w⟩ := tidy t (sign_odd _) same l
  refine ⟨q,Q',A',outerBlock β H,D,?_,Postorder.Job.again g,outer_legal _ l,
    out_zero _ _,w.trans m,v,?_⟩
  · rw [u];exact y
  apply Restitch.played g size
  intro i x
  exact (b.initial β.zone i x).trans (ite_eq_right id)

end NR53.Repair.Actual.Retie
