import NR53.InitLabPeriodAtBase
import NR53.InitLabPeriodVirtual
import NR53.InitLabPeriodTier

/-! A virtual marker is an identity layer at the current prices. The same family is realized above it. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix
variable {mask : Mem Bool} {ρ len : Mem ℕ}
open scoped Classical
open Phys.Reader
variable {p s π : Fin n → ℤ} {L K : Set (Fin n)} {γ : Fin n → Bool}
  {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u w : Fin n → Pile F} {c : Fin n}
  {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {v : Fin n → Fin n → F}
namespace Bound

theorem flat_marker (a : j ∈ L) (e : ∃ i ∈ L, i ≠ j) (o : ∀ i, s i % 2 = 1)
    (p : Fin n → ℤ) (v : 0 < t) :
    Shelf s p (fun i => virtualPile F i.val j.val t) j L (leaf F p s j L) := by
  rw [virtual_family p s j L (-(t:ℤ))]
  refine (virtual_shelf a e o _ v).move ?_ (fun _ _ => .refl _)
  intro i _
  unfold stretch
  split <;> ring

theorem anchor_shelf (a : Shelf s p u j L P) (o : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ L, TrueDepth (u i)) (q : AtBase mask ρ len u j L) :
    Shelf s p (adjusted n mask ρ len u) j L P := by
  induction a with
  | @flat p u j L P h b z y =>
    have e (i) (m : i ∈ L) := (v i m).head.mp (z i m)
    by_cases t : mask j.val = true
    · rw [y]
      refine (flat_marker h b o p (q.positive _ h t)).move (fun _ _ => rfl) ?_
      intro i m
      rw [q.ghost m (e _ m) t]
      exact .refl _
    exact .flat h b (fun _ m => by rw [q.real m (e _ m) t];exact z _ m) y

  | @high p u j L P B t h b pos amount same points inside _ place valid ih =>
    refine .high (d:=reposition B mask ρ len) h b pos ?_ same (shifted_points points) ?_ ?_ place valid
    · intro i m
      exact (anchor_step mask ρ len i.val (points.exists_at i m)).1.trans (amount _ m)
    · exact ⟨inside.child,inside.subset,inside.pinned,inside.price,
        inside.distinct,inside.legal,inside.raw⟩
    intro k r
    refine ih _ r ?_ (q.down points (inside.subset _ r))
    intro i m
    have y := inside.subset k r m
    have z := points.from_old i y
    exact ((v i y).below.pop (points.exists_at _ y)).same
      ⟨z.len.symm,z.height.symm,fun _ l => (z.cells _ (l.trans_eq z.height.symm)).symm⟩

/-! A marker counts for stack depth. The new pivot rule ignores precisely that one extra record. -/
def floorAt (n : ℕ) (mask : Mem Bool) :=
  fun i : Fin n => if mask i.val then 1 else (0:ℕ)

theorem adjusted_child (v : ∀ i ∈ L, 0 < (u i).2.1) :
    childAt (adjusted n mask ρ len u) L c = childAt u L c := by
  ext i
  refine and_congr_right fun h => ?_
  rw [adjusted,(anchor_step mask ρ len i.val (v _ h)).2.1]

theorem anchor_tier (a : Tier 0 γ u L j) (q : AtBase mask ρ len u j L) :
    Tier (floorAt n mask) γ (adjusted n mask ρ len u) L j := by
  induction a with
  | @flat u L j h b z =>
    by_cases t : mask j.val = true
    · refine ordered_tier ((virtual_tree (F:=F) h b (len j.val)).change ?_) _
      intro i m
      rw [q.ghost m (z _ m) t]
      exact .inr (.refl _)
    exact .flat h b (fun _ m => by rw [q.real m (z _ m) t];exact z _ m)
  | @more u L j h b v addr _ rule ih =>
    refine .more h b (fun i m => ?_) (fun i m => ?_) ?_ ?_
    · rw [adjusted,anchor_size]
      exact (v i m).trans_le (Nat.le_add_right _ _)
    · rw [adjusted,(anchor_step mask ρ len i.val (v i m)).2.1]
      exact addr i m

    · intro c m
      rw [adjusted_child v] at m ⊢
      exact (ih c m (q.branch v)).change (fun i t =>
        .inr (anchor_step mask ρ len i.val (v i t.1)).2.2)
    intro c
    rw [adjusted_child v]
    intro t p
    refine rule c t ?_
    simp only [floorAt,Bands.lower,Pile.pop,adjusted,anchor_size] at p ⊢
    change 0 < (u c).2.1 - 1
    omega

end Bound

end NR53.Branched.Rescan.Period
