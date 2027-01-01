module

public import Delta.Narrow

/-! Implementation of the polynomial right kernel and exact rank test.
Only ordinary polynomial products (Fast) remain to be instantiated. -/
@[expose] public section

namespace Delta
open Matrix Polynomial View Sum
noncomputable section

variable {W F : Type*} [Field F] {r : Rate} {D n h p : ℕ}
    {I J L R K : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype R] [Fintype K]
    {Γ : View W F} {G : W → Matrix I J F[X]} {s : J → ℕ}

theorem kernel_tail (f : Fast W F r D p) (ih : ∀ a < n, KernelClaim W F r D p a)
    (hn : Fintype.card I = n) (hk : Fintype.card J = n + Fintype.card K)
    (e : Limits r D n (Fintype.card J) (mass s))
    (nj : Fintype.card L + Fintype.card R = Fintype.card J)
    {A : W → Matrix J L F[X]} {B : W → Matrix J R F[X]} {H : W → Matrix I R F[X]}
    {u : L → ℕ} {t : R → ℕ} (ht : ∀ i, h ≤ t i) (ht' : mass t ≤ D)
    (q : Narrow n (mass s) h u (fun i => t i - h))
    (ha : Γ.HasP A) (hb : Γ.HasP B) (hh : Γ.HasP H)
    (ba : ∀ w, Γ.live w → Bound (A w) s u) (bb : ∀ w, Γ.live w → Bound (B w) s t)
    (bh : ∀ w, Γ.live w → Bound (H w) 0 (fun i => t i - h))
    (red : ∀ w, Γ.live w → Reduction (G w) (A w) (B w) (H w) h) :
    Plan r Γ (coreCost p D n + 70*fee p D*n) (KResult G s K) := by
  by_cases hw : n ≤ Fintype.card R
  · let V := Fin (Fintype.card R - n)
    have hv : Fintype.card V = Fintype.card R - n := Fintype.card_fin _
    have hr : Fintype.card R = n + Fintype.card V := by omega
    have ec := e.smaller q.count hw (q.cost hw)
    refine (core_kernel f ih hn hr ec q.count hh bh).bind ?_
    rintro Δ d (hfail|⟨T,a,hT,hma,bT⟩)
    · exact Plan.pure (.inl fun w hx hg =>
        hfail w hx ((red w (d.1 w hx)).equivalent.mp hg))
    have hm := q.lift a hr hma
    have hf : mass (fun i => a i + h) ≤ D := by
      rw [mass_pair] at hm
      have := e.room
      omega
    have := e.narrow
    refine (e.mul f e.narrow (by omega) (by omega) ht' hf (hb.mono d) hT
      (fun w hx => (bb _ (d.1 w hx)).lower)
      (fun w hx => Bound.back ht (bT w hx).2)).post ?_
    intro Λ z hbt
    have hc : Fintype.card K = Fintype.card (L ⊕ V) := by rw [Fintype.card_sum]; omega
    apply KResult.cols (K := L ⊕ V) _ (Fintype.equivOfCardEq hc)
    refine .inr ⟨_,_,(ha.mono (d.trans z)).cols hbt,hm,?_⟩
    intro w hx
    have h₁ := (d.trans z).1 w hx
    have h₂ := bT w (z.1 _ hx)
    exact ⟨(red _ h₁).expand h₂.1, (ba _ h₁).cols ((bb _ h₁).mul (Bound.back ht h₂.2))⟩
  · exact Plan.pure (.inl fun w hx hg => hw (hn ▸ ((red w hx).equivalent.mp hg).width))

theorem kernel_split [DecidableEq J] (f : Fast W F r D p)
    (ih : ∀ a < n, KernelClaim W F r D p a)
    (hn : Fintype.card I = n) (hk : Fintype.card J = n + Fintype.card K)
    (e : Limits r D n (Fintype.card J) (mass s))
    (hg : Γ.HasP G) (bg : ∀ w, Γ.live w → Bound (G w) 0 s)
    (hp : h = precision n (mass s))
    {P : W → Matrix J J F[X]} {δ : J → ℕ}
    (hP : Γ.HasP P) (ap : ∀ w, Γ.live w → Approx (G w) s h (P w) δ)
    (σ : L ⊕ R ≃ J) (lo : ∀ i, δ (σ (inl i)) < h) (hi : ∀ i, h ≤ δ (σ (inr i))) :
    Plan r Γ (70*fee p D*n + (coreCost p D n + 70*fee p D*n)) (KResult G s K) := by
  by_cases hx : ∃ w, Γ.live w
  · obtain ⟨w,hw⟩ := hx
    let u := δ ∘ σ ∘ inl
    let t := δ ∘ σ ∘ inr
    let A := fun w => (P w).submatrix id (σ ∘ inl)
    let B := fun w => (P w).submatrix id (σ ∘ inr)
    have nj := Fintype.card_congr σ
    rw [Fintype.card_sum] at nj
    have hd : mass u + mass t ≤ mass s + n*h := by
      rw [← hn]
      exact (mass_split δ σ).le.trans (ap w hw).budget
    have q := Narrow.make t hi hd e.pos hp
    have hl := e.height hp
    have hwid := e.narrow
    have hh := e.room
    have hs : mass s ≤ D := by omega
    have ht : mass t ≤ D := by
      have hhi := (precision_size e.pos (mass s)).2.2
      rw [← hp] at hhi
      omega
    have ba (w) (hw : Γ.live w) : Bound (A w) s u :=
      (ap w hw).bound.sub id (σ ∘ inl)
    have bb (w) (hw : Γ.live w) : Bound (B w) s t :=
      (ap w hw).bound.sub id (σ ∘ inr)
    refine (e.mul f (by omega) e.narrow (by omega) hs ht hg
      (hP.sub id (σ ∘ inr)) bg bb).bind ?_
    intro Δ d hgb
    exact kernel_tail f ih hn hk e nj hi ht q ((hP.sub id (σ ∘ inl)).mono d)
      ((hP.sub id (σ ∘ inr)).mono d) (hgb.skip h) (fun w hw => ba _ (d.1 _ hw))
      (fun w hw => bb _ (d.1 _ hw)) (fun w hw =>
        ((bg w (d.1 _ hw)).mul (bb w (d.1 _ hw))).after h)
      (fun w hw => split_reduction (bg _ (d.1 _ hw)) (ap _ (d.1 _ hw)) σ lo)
  · exact Plan.pure (.inl fun w hw => (hx ⟨w,hw⟩).elim)

theorem kernel_claim (f : Fast W F r D p) (n : ℕ) : KernelClaim W F r D p n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I J K _ _ _ Γ G s hn hk e hg bg
    let h := precision n (mass s)
    have hh := e.height (h := h) rfl
    have he := e.pos
    have he' := e.wide
    have hw := e.narrow
    have hl := e.lim
    have hd := e.size
    have cost : 100*fee p D*n + (70*fee p D*n + (coreCost p D n + 70*fee p D*n))
        ≤ kcost p D n := by
      unfold coreCost kcost
      linarith only [Nat.zero_le (fee p D*n)]
    have plan := approximation f (by omega) (by omega) (by omega) (by omega)
      hh.1 hh.2.1 (hg.first h) s
    refine Plan.weaken ((plan.weaken (e.approx p rfl)).bind ?_) cost
    rintro Δ d ⟨P,δ,hP,ap⟩
    exact kernel_split f ih hn hk e (hg.mono d) (fun w hw => bg _ (d.1 _ hw)) rfl
      hP ap (Equiv.sumCompl fun j => δ j < h) (fun i => i.property)
      (fun i => le_of_not_gt i.property)

theorem kernel (f : Fast W F r D p) (K : Type) [Fintype K]
    (hk : Fintype.card J = Fintype.card I + Fintype.card K)
    (e : Limits r D (Fintype.card I) (Fintype.card J) (mass s))
    (hg : Γ.HasP G) (bg : ∀ w, Γ.live w → Bound (G w) 0 s) :
    Plan r Γ (kcost p D (Fintype.card I)) (KResult G s K) :=
  kernel_claim f _ rfl hk e hg bg

end
end Delta
