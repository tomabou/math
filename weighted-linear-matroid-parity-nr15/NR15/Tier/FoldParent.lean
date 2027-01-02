import NR15.Tier.FoldClock
/-! Consecutive ancestors in depth have no intervening operation
whose support contains even a single axis of the child. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

theorem overlap (u : i ∈ Body p q) (v : i ∈ Body p r) (a : time q < time r) :
    bot q < top r ∧ Body p r ⊆ Core p q := by
  apply core_hit u v
  by_contra! t
  rcases le_or_gt (top q) (bot r) with l|l
  · exact a.ne.symm (congrArg time (same_slot v u t l))
  exact a.not_ge (earlier_time (.inl (l.trans_le (depth p q)))).le

theorem parent_of (p : Level.Sound n x) (a : 0 < top q) : ∃ r, Child p r q := by
  let d := top q - 1
  have m := in_body.mp (home p q)
  obtain ⟨j,w⟩ := (Level.layers p.own p.order d).covers (hub p q)
    ((Nat.sub_le _ _).trans m.1)
  have b := lift_wide (wide le_rfl (depth p q)) m
    (within p w m (Nat.sub_le _ _)) j
  obtain ⟨r,⟨e,l,z⟩,_⟩ := unique p b
  have v : hub p q ∈ Body p r := by
    have k : hub p q ∈ Level.cell x d (hub p r) := e.symm ▸ w
    exact in_body.mpr (within p (in_body.mp (home p r)) (resident p (wide l z)) l k)
  have h : top r < top q := by unfold d at l;omega
  obtain ⟨t,k⟩ := core_hit v (home p q) h
  exact ⟨r,by unfold d at z;omega,k⟩

theorem child_before (h : Child p q r) : time q < time r :=
  earlier_time (.inl h.bot)

theorem child_gap (u : Child p q r) (v : i ∈ Body p r)
    (b : time q < time s) (c : time s < time r) :
    i ∉ Body p s := by
  intro h
  have l := (overlap (u.sub v) h b).1
  have t := (overlap h v c).1
  have := u.1
  have := depth p s
  omega

theorem split_slot (p : Level.Sound n x) (m : Physical x C) (u : Apart x d i j) :
    ∃ q : Slot x, top q ≤ d ∧ d ≤ bot q ∧ i ∈ Level.cell x d (hub p q) ∧
      j ∈ Level.cell x d (hub p q) := by
  obtain ⟨q,⟨e,a,b⟩,_⟩ := unique p (m.inner _ _ _ u).1
  refine ⟨q,a,b,?_,?_⟩
  · rw [e]; exact Level.location p u.1.1.le
  rw [e]
  exact ⟨u.1.2.1.le,u.1.2.2.symm.trans (Level.location p u.1.1.le).2⟩

theorem in_limit (a : top q ≤ d) (b : d ≤ bot q)
    (t : i ∈ Level.cell x d (hub p q)) : i ∈ Body p q :=
  in_body.mpr (within p (in_body.mp (home p q)) (resident p (wide a b)) a t)

theorem split_stops (u : Apart x d i j) (b : d ≤ bot q)
    (t : i ∈ Body p q) (g : time q < time r)
    (m : i ∈ Body p r) : j ∉ Body p r := by
  intro w
  have z := (overlap t m g).1
  exact u.2 ((near_iff p).mpr (Level.earlier p.own p.order
    (by omega : d+1 ≤ top r) ⟨_,in_body.mp m,in_body.mp w⟩)).2.2

theorem exit_depth (u : Apart x d i j) (a : top q ≤ d) (b : d < bot q)
    (l : i ∈ Core p q) (w : j ∈ Level.cell x d (hub p q)) :
    gate p q j = d+1 ∧ j ∈ Body p q \ Core p q := by
  have m := persists l (Nat.le.step a) b
  have v : j ∉ Level.cell x (d+1) (hub p q) := fun h => u.2 (m.2.trans h.2.symm)
  have y := (gate_iff a b.le).mp w
  have z := mt (gate_iff (Nat.le.step a) b).mpr v
  exact ⟨by omega,mem_sdiff.mpr ⟨in_limit a b.le w,fun t => v (persists t (Nat.le.step a) b)⟩⟩

end Wave
end NR15.Tier.Fold
