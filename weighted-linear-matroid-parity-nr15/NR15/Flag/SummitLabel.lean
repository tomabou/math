import NR15.Flag.SummitKeys

/-! Restore visible labels, ranks and prices, including the
unwritten pivot slots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR53.Phys NR53.Phys.Bands NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front NR53.Skew NR53.Skew.Hubs NR53.Packing Finset Matrix Module
open NR15.Root.Tags NR15.Tier.Tree NR15.Run NR15.Tier NR15.Root
open Numerical Course Sight
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N m : ℕ}
  {x : Cabinet F} {M : Fold.Panel F} {y : Publication F N (Fin m)}
  {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
  {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
  {ξ : Fold.Slot x → BasisAt F N} {γ : Fold.Slot x → TagAt N} {ψ : BasisAt F N}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  {δ : ℝ} (pos : 0 < δ) {z : Course.State F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)} {Q : H → Tagged F (Fin N) (Fin m)}
  (stack : Stacked R x P)
  [Fintype U] [Fintype H] [DecidableEq H]
  (q : Calendar A τ f pay (Front.paint N x.1.1) R (evalAt N x.1.1.1.2) (piles N x) P Set.univ Q)
  (safe : Safe Q Set.univ)
  (eq : ∀ i, y 0 i = Q (R.ofAxis i))
  (done : Course.Finished r.sound M y (Front.paint N x.1.1) (Course.count N) z ξ γ ψ)
  {d : H → Ledger F N (Fin m)} {θ : ∀ l, (d l).Slot → Fin N}
  (g : ∀ l, Vault.Registered x y (Front.paint N x.1.1) M z ψ (R.hub l) (d l) (θ l))
local notation "v₁" => load M z N (Level.count x)
local notation "s₁" => Front.paint N (Prod.fst (Prod.fst x))


local notation "q₁" => ((M,z) : Vault.Shelf F)
local notation "n₁" => Course.visits N (Level.count x)

include r g in
theorem pivot (l : H) :
    Vault.data (q₁) (θ l none).val = (0,x.1.1.1.2 (R.hub l).val,0) := by
  have w := (Vault.axis_name r (θ l none)).trans ((g l).inside none).2
  change Vault.note M _ _ = _
  rw [Vault.note,w,(g l).pivot,ite_eq_left rfl,Vault.raw_wage r]

include r g
theorem ordering (i : Crown.Cells d) :
    (panel (v₁)).rank (addr θ i) = Crown.rank d i := by
  refine (tab_in 0 (fun l => (Vault.data (q₁) l).1) (θ i.1 i.2).isLt).trans ?_
  rcases i with ⟨l,_|a⟩
  · exact congrArg Prod.fst (pivot r g l)
  exact (g l).order a

theorem pricing (i : Crown.Cells d) :
    (panel (v₁)).wage (addr θ i) = Crown.wage d R (evalAt N x.1.1.1.2) i := by
  refine (tab_in 0 (fun l => (Vault.data (q₁) l).2.1) (θ i.1 i.2).isLt).trans ?_
  rcases i with ⟨l,_|a⟩
  · exact congrArg (fun v => v.2.1) (pivot r g l)
  exact (g l).wage a

theorem labels (i : Crown.Cells d) :
    DNS.Stack.Lists ((book (v₁)).2.2 (addr θ i)) ((Crown.label d i).image Fin.val) := by
  have h : (book (v₁)).2.2 (addr θ i) = Vault.tags (q₁) (n₁) (θ i.1 i.2).val :=
    tab_in (0,fun _ => 0) (Vault.tags (q₁) (n₁)) (θ i.1 i.2).isLt
  rw [h]
  rcases i with ⟨l,_|a⟩
  · change DNS.Stack.Lists (Vault.tags (q₁) (n₁) (θ l none).val)
      ((∅ : Finset (Fin m)).image Fin.val)
    rw [Vault.tags,pivot r g l]
    change DNS.Stack.Lists (0,fun _ => 0) _
    simp [DNS.Stack.Lists,DNS.RangeCheck.support]
  exact (g l).labels a

end NR15.Flag.Ordered.Bottom.Pass.Summit
