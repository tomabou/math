import NR15.Flag.TransferLimits
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}


namespace Change
variable (g : Change e₂ e evt hits α π)
    (r₀ : root e₂.p q₂) (r₁ : root e.p q)
    (p₀ : Ridge.paired e₂.p e.p evt α q₂ q)
    {U : Mix.Shelf}
include g r₀ r₁ p₀

theorem sparse (a₂ : Receipt e₂ q₂) (j : e₂.J ≤ e.J)
    (b : Mix.Same U (packet a₂.T (left e₂ evt q₂))) (c : Bool) :
    (Mix.get U c).1 ≤ (18*e.J+2)*Ridge.rows e.p q c := by
  let k := cut e₂.p evt q₂ - 1
  let i := priorB e₂ e evt α q - 1
  have pos : 0 < cut e₂.p evt q₂ := by
    by_contra! l
    have a := g.positive r₀ r₁ p₀
    rw [← g.elapsed r₀ r₁ p₀,left,Nat.eq_zero_of_le_zero l,(regular _ _).start] at a
    exact (lt_irrefl _ a)
  have l : k ≤ Ridge.pos e₂.p q₂ := by have := g.old_cache.bound q₂;unfold k;omega
  have m : i ≤ Ridge.pos e.p q := by have := g.new_cache.bound q;unfold i;omega
  have w : left e₂ evt q₂ = Ridge.finish e₂.p (Ridge.cell e₂.p q₂ k) := by
    have y := (Ridge.current l).1.prefix_time (le_refl (Ridge.pos e₂.p
      (Ridge.cell e₂.p q₂ k)+1))
    rw [← show time e₂.p q₂ (Ridge.pos e₂.p (Ridge.cell e₂.p q₂ k)+1) =
      Ridge.finish e₂.p (Ridge.cell e₂.p q₂ k) from y,(Ridge.current l).2]
    unfold k left;rw [Nat.sub_add_cancel pos]
  have h := g.last r₀ r₁ p₀
  have x : Ridge.rows e₂.p (Ridge.cell e₂.p q₂ k) c = Ridge.rows e.p (Ridge.cell e.p q i) c := by
    cases c
    · exact (h.width e₂.p e.p e₂.env.inc g.kept).symm
    exact (h.rows e₂.p e.p e₂.env.inc g.kept).symm
  have z := a₂.done.course.stored (e₂.nonempty q₂)
  rw [b.size c Mix.classify_orderly]
  exact (Mix.cabinet_size (z.sequence.flags c)
    ((regular _ _).mono (g.old_cache.bound q₂) le_rfl)).trans
    ((a₂.compact (Ridge.current l).1 w.le c).trans (Nat.mul_le_mul
      (by omega) (x.le.trans (Ridge.current m).1.monotone)))

theorem relocated (D : Ledger e₂ v₂) (j : e₂.J ≤ e.J)
    (h : Flock.Framed e₂.p e₂.K e₂.J e₂.stamp q₂ (D.cells (cut e₂.p evt) q₂) U) :
    Flock.Framed e.p e.K e.J e.stamp q ((g.retain D).C q) (Mix.union U U) := by
  rw [g.storage D r₀ p₀]
  have p : left e₂ evt q₂ ≠ 0 := (g.elapsed r₀ r₁ p₀).trans_ne (g.positive r₀ r₁ p₀).ne'
  have y : D.cells (cut e₂.p evt) q₂ = cabinet (D.book q₂ r₀).T (left e₂ evt q₂) := by
    unfold left at p
    rw [Ledger.cells,dite_eq_left r₀,ite_eq_right p]; rfl
  rw [y] at h ⊢
  have b : Mix.Same (Mix.union U U) (packet (D.book q₂ r₀).T (left e₂ evt q₂)) := by
    refine ⟨Mix.union_orderly,?_⟩
    have e : Mix.Records (packet (D.book q₂ r₀).T (left e₂ evt q₂))
        (cabinet (D.book q₂ r₀).T (left e₂ evt q₂)) := Mix.Pack.recorded
    intro c i
    rw [Mix.union_mem,or_self,h.records,e]
  refine ⟨⟨?_,?_⟩,?_,g.sparse r₀ r₁ p₀ _ j b⟩
  · rintro c d i v w ⟨k,m,rfl⟩ ⟨l,v,rfl⟩
    exact congrArg π (h.valid c d i k l m v)
  · rintro c i v ⟨w,⟨s,_⟩,_⟩
    obtain ⟨t,z,u⟩ := Weave.mem_saved.mp s
    exact g.labels r₀ r₁ p₀ _ z (Mix.all_wanted u)
  intro c i
  rw [b.equal]
  have e : Mix.Records (packet (D.book q₂ r₀).T (left e₂ evt q₂))
      (cabinet (D.book q₂ r₀).T (left e₂ evt q₂)) := Mix.Pack.recorded
  rw [e]
  exact ⟨fun ⟨k,u⟩ => ⟨_,k,u,rfl⟩,fun ⟨_,k,m,_⟩ => ⟨k,m⟩⟩
end Change
end NR15.Flag.Aux.Vessel.Win
