module

public import Delta.KernelResult

/-! Solve a narrowed system by eliminating its top rows followed by
the bottom rows in the coordinates supplied by the first kernel. -/
@[expose] public section

namespace Delta
open Matrix Sum View Polynomial
noncomputable section

def KernelClaim (W F : Type*) [Field F] (r : Rate) (D p n : ℕ) : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {Γ : View W F} {A : W → Matrix I J F[X]} {s : J → ℕ},
    Fintype.card I = n → Fintype.card J = n + Fintype.card K →
    Limits r D n (Fintype.card J) (mass s) → Γ.HasP A →
    (∀ w, Γ.live w → Bound (A w) 0 s) →
    Plan r Γ (kcost p D n) (KResult A s K)

def coreCost (p D n : ℕ) := 400*fee p D*n*Nat.clog 2 n + 140*fee p D*n

variable {W F : Type*} [Field F] {r : Rate} {D p n : ℕ}
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {Γ : View W F} {s : J → ℕ}

theorem rows_kernel (f : Fast W F r D p) (ih : ∀ a < n, KernelClaim W F r D p a)
    {A : W → Matrix I J F[X]} {B : W → Matrix L J F[X]}
    (sp : Split (Fintype.card I) (Fintype.card L) n)
    (hk : Fintype.card J = n + Fintype.card K)
    (e : Limits r D n (Fintype.card J) (mass s)) (he : 2*Fintype.card J ≤ 3*n)
    (hA : Γ.HasP A) (hB : Γ.HasP B)
    (ba : ∀ w, Γ.live w → Bound (A w) 0 s) (bb : ∀ w, Γ.live w → Bound (B w) 0 s) :
    Plan r Γ (coreCost p D n) (KResult (fun w => fromRows (A w) (B w)) s K) := by
  let U := Fin (Fintype.card J - Fintype.card I)
  have hl : Fintype.card U = Fintype.card J - Fintype.card I := Fintype.card_fin _
  have hs := sp.sum
  have ha : Fintype.card J = Fintype.card I + Fintype.card U := by omega
  have hb : Fintype.card U = Fintype.card L + Fintype.card K := by omega
  have la := e.shrink sp.pos.1 sp.balance.1 sp.lt.1.le he (by omega) le_rfl
  have sc : mass s ≤ D := by have := e.room; omega
  have hU : Fintype.card U ≤ 5*n := by omega
  have hc : kcost p D (Fintype.card I) + (70*fee p D*n +
      (kcost p D (Fintype.card L) + 70*fee p D*n)) ≤ coreCost p D n := by
    have h := sp.kcost p D
    rw [show kcost p D n = 400*fee p D*n*Nat.clog 2 n + 400*fee p D*n by unfold kcost; ring] at h
    unfold coreCost
    linarith only [h]
  refine Plan.weaken ((ih _ sp.lt.1 rfl ha la hA ba).bind ?_) hc
  rintro Δ g (hfail|⟨T,u,ht,hu,xt⟩)
  · exact Plan.pure (.inl fun w hw h => hfail w hw h.top)
  have lb : Limits r D (Fintype.card L) (Fintype.card U) (mass u) :=
    e.shrink sp.pos.2 sp.balance.2 sp.lt.2.le (by omega) (by omega) hu
  have hL : Fintype.card L ≤ 5*n := by omega
  refine (e.mul f hL e.narrow hU sc (hu.trans sc) (hB.mono g) ht
    (fun w hw => bb w (g.1 w hw)) (fun w hw => (xt w hw).2)).bind ?_
  intro Λ g' hbt
  refine (ih _ sp.lt.2 rfl hb lb hbt (fun w hw =>
    (bb w ((g.trans g').1 w hw)).mul (xt w (g'.1 w hw)).2)).bind ?_
  rintro Θ g'' (hfail|⟨V,v,hv,hv',xv⟩)
  · exact Plan.pure (.inl fun w hw h => hfail w hw
      (((xt w ((g'.trans g'').1 w hw)).1.bottom _).mp h))
  have hk' : Fintype.card K ≤ 5*n := by omega
  refine (e.mul f e.narrow hU hk' (hu.trans sc) (hv'.trans (hu.trans sc))
    (ht.mono (g'.trans g'')) hv (fun w hw => (xt w ((g'.trans g'').1 w hw)).2.lower)
    (fun w hw => (xv w hw).2)).post ?_
  intro Ξ g₃ htv
  refine .inr ⟨_,v,htv,hv'.trans hu,fun w hw => ?_⟩
  have x := xt w (((g'.trans g'').trans g₃).1 w hw)
  have y := xv w (g₃.1 w hw)
  exact ⟨x.1.join y.1, x.2.mul y.2⟩

theorem core_kernel (f : Fast W F r D p) (ih : ∀ a < n, KernelClaim W F r D p a)
    {G : W → Matrix I J F[X]} (hn : Fintype.card I = n)
    (hk : Fintype.card J = n + Fintype.card K)
    (e : Limits r D n (Fintype.card J) (mass s)) (he : 2*Fintype.card J ≤ 3*n)
    (hg : Γ.HasP G) (bg : ∀ w, Γ.live w → Bound (G w) 0 s) :
    Plan r Γ (coreCost p D n) (KResult G s K) := by
  classical
  have := e.pos
  by_cases h1 : n = 1
  · refine (scalar_kernel G s K (hn.trans h1) (by omega) (by omega)
      (by have := e.room; omega : mass s ≤ D) hg bg).weaken ?_
    have hfee : D ≤ fee p D :=
      (Nat.le_mul_of_pos_left D f.pos).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    rw [coreCost,h1,Nat.clog_one_right]
    have := e.size
    simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    omega
  · obtain ⟨S,sp,_⟩ := split_columns (fun _ : I => 0) (by omega)
    rw [hn] at sp
    let q := Equiv.sumCompl (fun i => i ∈ S)
    let i := fun u : S => u.val
    let j := fun u : {x // x ∉ S} => u.val
    let A := fun w => (G w).submatrix i id
    let B := fun w => (G w).submatrix j id
    refine (rows_kernel f ih sp hk e he (hg.sub i id) (hg.sub j id)
      (fun w hw => (bg w hw).sub i id) (fun w hw => (bg w hw).sub j id)).post ?_
    intro Δ _ h
    apply KResult.rows q
    have eq : (fun w => (G w).submatrix q id) = (fun w => fromRows (A w) (B w)) := by
      funext w
      ext (l|l) c : 1 <;> rfl
    rw [eq]
    exact h

end
end Delta
