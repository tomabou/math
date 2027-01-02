import NR15.Reed.Dormant

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reed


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
variable {a a' : Fin n → Fin n} {h h' : Fin n → Pile F}
open NR53.Repair NR53.Repair.Actual.Forest Matrix NR15.Pine
variable {i₀ : Fin n}


theorem paired_eval (a : Reel.Orderly n f) (b : Reel.Orderly n g)
    (uf : k < f.1) (ug : l < g.1)
    (w : PairedRow n f g k l) (m : active f μ i k)
    (e : ∀ r ∈ Old.area n f k, Reel.uncharged f μ k j r = Reel.uncharged g μ l j r) :
    Reel.uncharged f μ (k+1) j i = Reel.uncharged g μ (l+1) j i := by
  have p := calm.mp m.2
  have q : ¬ Reel.flagged g μ l := calm.mp (w.zone ▸ m.2)
  unfold Reel.uncharged at *
  rw [Filtered.taken p,Filtered.taken q,Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro r _
  by_cases c : r ∈ Old.area n f k
  · rw [e _ c,paired_step uf ug w r c i]
  have z : r ≠ i := fun h => c (h.symm ▸ m.1)
  rw [(a.localAt k uf).outer (.inl c),
    (b.localAt l ug).outer (.inl (show r ∉ Old.area n g l from w.zone ▸ c)),
    Matrix.one_apply_ne z,mul_zero,mul_zero]

theorem paired_prefix (a : Reel.Orderly n f) (b : Reel.Orderly n g) (j : Fin n)
    (hf : Shield n f Z t) (hg : Shield n g Z u)
    (w : Echo n f g Z t u) (m : Calm μ Z)
    (i : Fin n) (h : i ∈ Z) :
    Reel.uncharged f μ t j i = Reel.uncharged g μ u j i := by
  induction t using Nat.strong_induction_on generalizing u Z i with
  | h t ih =>
    by_cases p : ∃ k < t, i ∈ Old.area n f k
    · obtain ⟨v,d,c⟩ := p
      obtain ⟨k,tk,_,p⟩ := hf.form.peak hf.bound d c
      have z := hf.sub k tk.bound i h p
      obtain ⟨l,tl,q⟩ := w.mirror tk hf hg z
      have r : i ∈ Old.area n g l := q ▸ p
      obtain ⟨s,pre⟩ := w.pair tk tl z q
      have uf := tk.bound.trans_le hf.bound
      have ug := tl.bound.trans_le hg.bound
      have bg := hg.form.shield ug
      rw [← q] at bg
      have u₁ := inert (μ:=μ) (i:=i) a tk.bound hf.bound (fun _ o k y =>
        Set.disjoint_left.mp (tk.end_at _ o k) p y.1) j
      have u₂ := inert (μ:=μ) (i:=i) b tl.bound hg.bound (fun _ o k y =>
        Set.disjoint_left.mp (tl.end_at _ o k) r y.1) j
      exact u₁.trans ((paired_eval a b uf ug s ⟨p,m.sub z⟩
        (ih k tk.bound (hf.form.shield uf) bg pre (m.sub z))).trans u₂.symm)
    have c := inert (μ:=μ) (i:=i) a (Nat.zero_le _) hf.bound
      (fun o _ k y => p ⟨o,k,y.1⟩) j
    have q : ∀ o, 0 ≤ o → o < u → ¬ active g μ i o := by
      intro o _ d r
      obtain ⟨l,b₁,_,y⟩ := hg.form.peak hg.bound d r.1
      obtain ⟨k,x,e⟩ := w.symm.mirror b₁ hg hf (hg.sub _ b₁.bound i h y)
      exact p ⟨k,x.bound,e ▸ y⟩
    exact c.trans (inert b (Nat.zero_le _) hg.bound q j).symm


end NR15.Reed
