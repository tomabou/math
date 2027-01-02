import NR15.Flag.RibbonFees

/-! The masked lookup agrees on every previously enabled arm. -/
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


open Bundle NR15.Flag.Numerical

variable {X : ArrayIn F}
  (st : Bundle.Stores d₀ X.2.1.1)
  (base : ∀ i : Fin d₀.n, Bundle.name X.2.1.1 i.val < X.2.1.2)
  {l : Fin d₀.n} (dark : d₀.tint l = 1)
  {j₀ k₀ : ℕ}

include st in
theorem nonpivot (l : Fin d₀.n) :
    slotOf d₀ X.2.1 (some l) = Bundle.name X.2.1.1 l.val := by
  rw [slotOf,Counter.addr,place,ite_eq_right (by omega : d₀.n-l.val ≠ 0),st.len,
    Nat.sub_sub_self l.isLt.le]

include st base in
theorem at_pos (j₀ k₀ : ℕ) (b : k₀ < (align X).2.1.1.1)
    (m : dest (align X,j₀) k₀ = name X.2.1.1 l.val) :
    pos (align X,j₀) k₀ = l.val := by
  have z : (Counter.active X.2.1).2 k₀ < Counter.width X.2.1 := by
    apply Counter.inside
    rw [← (Counter.names X.2.1).1]
    exact mem_image.mpr ⟨k₀,mem_range.mpr b,rfl⟩
  let a := (Counter.active X.2.1).2 k₀
  change Counter.addr X.2.1 a = _ at m
  rw [Counter.addr] at m
  split at m
  · exact ((base l).ne m.symm).elim
  next e =>
    apply st.unique _ _ m
    · apply mem_range.mpr
      change Bundle.count X.2.1.1 - a < Bundle.count X.2.1.1
      change a < Counter.width X.2.1 at z
      rw [Counter.width] at z; omega
    rw [st.len]; exact mem_range.mpr l.isLt

include st base dark in
theorem exact_at (h : j₀ < total X.1) :
    response (project X) j₀ (slotOf d₀ X.2.1 (some l)) =
    if j₀%3 = 0 then 0 else
      if d₀.price l + low X.1 - wage X.1 (step X.1 (j₀/3)) (head X.1) +
          pairPrice X.1 j₀ = 0 then X.2.2.1 (side X.1 j₀) (name X.2.1.1 l.val) else 0 := by
  have a : place d₀.n (some l) ∈ Counter.slots X.2.1 := by
    rw [Counter.listed st]
    exact Counter.accept _ (.inr dark)
  obtain ⟨z,b,n⟩ := mem_image.mp (Counter.present a)
  let A := (align X,j₀)
  have m : dest A z = name X.2.1.1 l.val := by
    change Counter.addr X.2.1 ((Counter.active X.2.1).2 z) = _
    rw [n]; exact nonpivot st _
  have y : z < A.1.2.1.1.1 := mem_range.mp b
  have t := at_pos st base j₀ z y m
  rw [nonpivot st,response]
  change store (contacts (align X) j₀) X.2.1.2 _ _ = _
  rw [store_other _ _ (base l).ne,contacts,tab_in _ _ (show j₀ < total (align X).1.1 from h)]
  have q : filtered A (name X.2.1.1 l.val) = value A z := by
    rw [← m]
    apply scatter_on y
    intro k hk r
    have d := at_pos st base j₀ k hk (r.symm.trans m)
    change pos A k = l.val at d
    change pos A z = l.val at t
    rw [value,value,r,d,t]
  change pos A z = l.val at t
  rw [q,value,m,t,st.price]
  rfl

end Slip
end Pale
end NR15.Flag.Ordered

