import NR15.Flag.PaleSlip

/-! Three probe lines per pair, with the fresh pivot installed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)

namespace Pale
variable {a : Fold.Slot x} {b₀ : Level.Sound N x} {I : Ids}
  (u : Release x A τ f pay y g T z q)
  (start : Fold.top a ≤ g) (stop : g < Fold.bot a) (here : R.hub k = Fold.hub b₀ a)
  {b : ↥(TF.Children z k)} (stays : z.hubs.hub b.val = R.hub k)
  {l : ↥(TF.Children z k)} (gone : l ≠ b)
  (z₀ : Layout b₀ a I)
  [Fintype U]
  {e : ↥(TF.Children z k) → Ledger F N (Fin m)}
  {d₀ : Ledger F N (Fin m)}


variable {V : Batch.Input F} {src : ℕ → Fin m} {n : ℕ}
  (little : ∀ l : ↥(TF.Children z k), l ≠ b →
      Dyad M x s (g+1) (z.hubs.hub l.val) (e l))

namespace Slip
variable {X : ArrayIn F} {j₀ : ℕ}
  (ticket : X.1 = (M,a.val,I))
  (st : Bundle.Stores d₀ X.2.1.1)
  (base : ∀ i : Fin d₀.n, Bundle.name X.2.1.1 i.val < X.2.1.2)
  (q₀ : Pays X d₀)


theorem pivot (b : X.1 = (M,a.val,I)) : head X.1 = (Fold.hub r.sound a).val := by
  rw [b,head,r.valid.dir]
  rfl

include ticket st base q₀ in
theorem available (h : j₀ < total X.1) (l : d₀.Slot) (v : Counter.enabled d₀ l) :
    response X j₀ (slotOf d₀ X.2.1 l) =
      Probe.row N (query X.1 j₀) (readFace (Fold.hub r.sound a) d₀ l) := by
  cases l with
  | none =>
    change store _ _ _ X.2.1.2 = Probe.row N _ (axis F (Fold.hub r.sound a))
    rw [store_same,Probe.axisAt,pivot r ticket]
  | some l =>
    have e : Bundle.black X.2.1.1 l.val = true := by
      have h : d₀.tint l = 1 := v.resolve_left (by simp)
      rw [st.color] at h
      cases w : Bundle.black X.2.1.1 l.val
      · simp [TF.tone,w] at h
      rfl
    have c : slotOf d₀ X.2.1 (some l) = Bundle.name X.2.1.1 l.val := by
      rw [slotOf,Counter.addr,place,ite_eq_right (by omega : d₀.n-l.val ≠ 0),st.len,
        show d₀.n-(d₀.n-l.val)=l.val by omega]
    rw [c,response,store_other _ _ (base l).ne]
    exact q₀ _ h l (.inr e)

theorem row (h : j₀ < X.1.2.2.1) : Batch.row (plan X) j₀ = item X j₀ :=
  tab_in _ _ h

end Slip
end Pale
end NR15.Flag.Ordered

