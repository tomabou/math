import NR15.Pine.Seek

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pine


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}


open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}

structure Series (n : ℕ) (X : Refill.File F) (Z : Set (Fin n)) : Prop where
  valid : Legal n X.tape
  sort : Earlier n X.tape Z X.tape.1

theorem linked (a : Series n X Z) (b : Series n Y Z)
    (e : ∀ i ∈ Z, X.table.2 i.val = Y.table.2 i.val)
    (h : Shield n X.tape Z t) (j : Shield n Y.tape Z u)
    (w : Echo n X.tape Y.tape Z t u) (lim : t+u ≤ v) :
    Vote.Sync X Y (Function.Embedding.refl (Fin n)) Z t u := by
  induction v generalizing t u with
  | zero =>
    obtain rfl : t = 0 := by omega
    obtain rfl : u = 0 := by omega
    exact Vote.Sync.start (fun _ _ y => y) e
  | succ v ih =>
    by_cases c : ∃ k, t = k+1 ∧ ∀ i ∈ Z, i ∉ Old.area n X.tape k
    · obtain ⟨k,rfl,c⟩ := c
      have p : Echo n X.tape Y.tape Z k u :=
        fun i m => (Cedar.skipped (c i m)).symm.trans (w _ m)
      exact (ih (h.drop (Nat.le_succ _)) j p (by omega)).left h.bound c
    by_cases d : ∃ l, u = l+1 ∧ ∀ i ∈ Z, i ∉ Old.area n Y.tape l
    · obtain ⟨l,rfl,d⟩ := d
      have p : Echo n X.tape Y.tape Z t l := fun i m => (w _ m).trans (Cedar.skipped (d i m))
      exact (ih h (j.drop (Nat.le_succ _)) p (by omega)).right j.bound d
    cases t with
    | zero =>
      cases u with
      | zero => exact Vote.Sync.start (fun _ _ y => y) e
      | succ u =>
        refine False.elim (d ⟨u,rfl,fun i m g => ?_⟩)
        have y := (w i m).trans (at_head g)
        cases y
    | succ t =>
      cases u with
      | zero =>
        refine False.elim (c ⟨t,rfl,fun i m g => ?_⟩)
        have y := (w i m).symm.trans (at_head g)
        cases y
      | succ u =>
        have r : Old.area n X.tape t ⊆ Z := by
          by_contra z
          exact c ⟨t,rfl,fun i m g => z (h.sub _ (Nat.lt_succ_self _) _ m g)⟩
        have s : Old.area n Y.tape u ⊆ Z := by
          by_contra z
          exact d ⟨u,rfl,fun i m g => z (j.sub _ (Nat.lt_succ_self _) _ m g)⟩
        obtain ⟨x,y⟩ := w.peel h j a.sort b.sort r s
        exact (ih (h.drop (Nat.le_succ _)) (j.drop (Nat.le_succ _)) y (by omega)).step
          h.bound j.bound (facts a.valid b.valid x h.bound j.bound).1

theorem transferred (a : Series n X (Old.area n X.tape k))
    (b : Series n Y (Old.area n X.tape k)) (s₀ : Shape n X.tape) (s₁ : Shape n Y.tape)
    (d : k < X.count) (p : l < Y.count) (c : PairedRow n X.tape Y.tape k l)
    (w : Echo n X.tape Y.tape (Old.area n X.tape k) k l)
    (e : ∀ i ∈ Old.area n X.tape k, X.table.2 i.val = Y.table.2 i.val)
    (r₀ : Wins X n k) : Wins Y n l := by
  have h := s₀.shield d
  have h₀ := s₁.shield p
  rw [← c.zone] at h₀
  have z := linked a b e h h₀ w le_rfl
  obtain ⟨m,g⟩ := facts a.valid b.valid c d p
  intro j t i a₀ b₀ y
  have i₀ : i ∈ Old.area n X.tape k := (m.area _).mp a₀
  have j₀ : j ∈ Old.area n X.tape k := by
    obtain ⟨j',w',t'⟩ := s₀.named k d
    have eq : j' = j := Fin.ext (t'.symm.trans ((m.pin j).mpr t))
    exact eq ▸ w'
  apply (z.high i₀ j₀).mp
  apply r₀ _ ((m.pin j).mpr t) _ i₀
  · exact (z.price _ i₀).trans (b₀.trans (z.price _ j₀).symm)
  exact (g _ a₀).symm ▸ y

end NR15.Pine
