import NR15.Tier.FoldCover
/-! At one logarithmic size there is at most one child, and every
later intersection at this size lies along that same child. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

theorem lev_le (p : Level.Sound n x) (q : Slot x) : lev p q ≤ logFactor n := by
  have u := card_le_univ (Body p q)
  rw [Fintype.card_fin] at u
  exact Nat.log_mono_right (u.trans (Nat.le_add_right _ _))

theorem lev_pos (p : Level.Sound n x) (q : Slot x) :
    2 ^ lev p q ≤ #(Body p q) :=
  Nat.pow_log_le_self 2 (card_pos.mpr ⟨_,home p q⟩).ne'

theorem lev_more (p : Level.Sound n x) (q : Slot x) :
    #(Body p q) < 2 ^ lev p q * 2 := by
  rw [← pow_succ]
  exact Nat.lt_pow_succ_log_self Nat.one_lt_two _

theorem Child.sub (u : Child p q r) : Body p r ⊆ Body p q :=
  u.2.trans (shrink p q)

theorem Child.bot (u : Child p q r) : bot q < bot r :=
  u.1.symm.trans_le (depth p r)

theorem Child.unique (u : Child p q r) (v : Child p q s)
    (a : i ∈ Body p r) (b : i ∈ Body p s) : r = s :=
  same_slot a b (by rw [u.1,v.1]) (by rw [v.1,← u.1]; exact depth p r)

theorem heavy_unique (a : Heavy p q r) (b : Heavy p q s) : r = s := by
  by_contra h
  have d : Disjoint (Body p r) (Body p s) :=
    disjoint_left.mpr fun _ m n => h (a.1.unique b.1 m n)
  have k := card_le_card (union_subset a.1.sub b.1.sub)
  rw [card_union_of_disjoint d] at k
  have y := lev_pos p r
  have z := lev_pos p s
  rw [← a.2] at y
  rw [← b.2] at z
  have j := lev_more p q
  omega

theorem core_hit (u : i ∈ Body p q) (v : i ∈ Body p r) (g : top q < top r) :
    bot q < top r ∧ Body p r ⊆ Core p q := by
  have l : bot q < top r := lt_of_not_ge (fun m => g.ne (congrArg top (same_slot u v g.le m)))
  have b : IndexStack.wide (hub p r) (Level.cell x (top r) (hub p r)) :=
    wide le_rfl (depth p r)
  obtain ⟨j,y,w⟩ :=
    Seen.row .self ((Level.layers p.own p.order _).tree _ ⟨i,in_body.mp v⟩) b
  have k := within p (in_body.mp u) (in_body.mp v) g.le y
  have n : j ∈ black x (Body p q) :=
    mem_filter.mpr ⟨in_body.mpr k,Level.row_iff.mp w⟩
  rw [← same (depth p q) le_rfl] at n
  exact ⟨l,fun _ z => in_core.mpr (within p (Set.mem_toFinset.mp (mem_filter.mp n).1)
    y l.le (in_body.mp z))⟩

theorem chain (u : i ∈ Body p q) (v : i ∈ Body p r) (g : top q < top r)
    (m : lev p q = lev p r) : ∃ s, Heavy p q s ∧ Body p r ⊆ Body p s := by
  obtain ⟨b,o⟩ := core_hit u v g
  have h := in_body.mp v
  obtain ⟨j,w⟩ := (Level.layers p.own p.order (bot q+1)).covers i (b.trans_le h.1)
  have l := lift_wide (wide le_rfl (depth p r)) (in_body.mp (home p r)) (within p w h b) j
  obtain ⟨s,a,t,e⟩ := child_exists (o v) w l
  have k : Body p r ⊆ Body p s := fun _ y =>
    in_body.mpr (within p (in_body.mp t) h (by rw [a.1];exact b) (in_body.mp y))
  exact ⟨s,⟨a,le_antisymm (m.trans_le (Nat.log_mono_right (card_le_card k)))
    (Nat.log_mono_right (card_le_card a.sub))⟩,k⟩

end NR15.Tier.Fold
