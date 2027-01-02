import NR15.Flag.Profile
import NR15.Flag.SlotComplete
import NR15.Flag.PublicGrow

/-! The top ledger is full on all of its physical cell, including
the pivot. The proof is independent of the slot generation order. -/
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



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
    (v : AtCell x y s g i d)

include r v
theorem AtCell.dimension (u : Release x A τ f pay y g T z q) [Fintype U]
    (e : R.hub k = i) (w : Finset (Fin N)) (e₀ : ∀ j, j ∈ w ↔ j ∈ Level.cell x g i) :
    d.n+1 = #w := by
  subst i
  have h := v.retrieve r.sound.own r.sums u.slice u.now
  have z₀ := Ledger.total (Calendar.panel u.data u.active z u.calendar) h.1
  have a : w = univ.filter (fun j => R.ofAxis j = k) := by
    ext j;rw [e₀,u.slice.agrees v.resident.1,mem_filter,and_iff_right (mem_univ _)]
  rw [a]; simpa [Ledger.Slot] using z₀

omit v in
theorem Profile.complete (v : AtCell x y s (Fold.top a) (Fold.hub r.sound a) d)
    (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0) :
    d.n+1 = #(Fold.Body r.sound a) := by
  have p := grows (Fold.top a) (Nat.zero_le _) (Fold.hub r.sound a) (Fold.wide le_rfl (Fold.depth r.sound a))
  obtain ⟨U,H,b,D,R,p₀,h,P,T,z,q,u⟩ := calendar _ (Nat.zero_le _) ⟨_,p⟩
  exact v.dimension r u (u.same v.resident) _ (fun _ => Fold.in_body)

end NR15.Flag.Ordered
