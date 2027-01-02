import NR15.Flag.RidgeKey
import NR15.Flag.PublicGrow
/-! A stamp on any fixed axis is determined by its black count
and pivot colour. This yields a bound even for a thin long pile. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

theorem catalog (u : i ∈ Body p q) :
    Level.stamp x i (top q) = key p q ∧ Level.big x i.val (top q) = true := by
  have t := in_body.mp u
  have w : Level.head x i (top q) = hub p q := Fin.ext ((Level.head_eq p t.1).trans t.2)
  constructor
  · rw [Level.stamp,Level.area p t.1,w,NR15.Tier.Fold.key,Body,black_eq]
  rw [Level.big_iff p]
  exact ⟨t.1,by rw [Level.area p t.1,w]; exact wide le_rfl (depth p q)⟩

def pigment (p : Level.Sound n x) (q : Slot x) := Level.row x n (hub p q)

theorem injection (u : i ∈ Body p q) (v : i ∈ Body p r)
    (w : top q ≤ top r)
    (a : dark p q = dark p r) (b : pigment p q = pigment p r) : q = r := by
  have c := catalog u
  have d := catalog v
  have s : Body p r ⊆ Body p q := by
    rcases lt_or_eq_of_le w with h|h
    · exact (core_hit u v h).2.trans (shrink p q)
    rw [same_slot u v w (h.ge.trans (depth p q))]
  have y : (key p r).1 = (key p q).1 := eq_of_subset_of_card_le
    (filter_subset_filter _ s) a.le
  have e : (Level.stamp x i (top r)).1 = (Level.stamp x i (top q)).1 := by rw [c.1,d.1,y]
  have m := Level.link p d.2 w e
  change linked _ (Level.stamp x i (top r)).2 (Level.stamp x i (top q)).2 at m
  rw [c.1,d.1] at m
  rcases m with g|⟨g,t⟩
  · exact Fin.ext ((key_slot p q).unique p ((Prod.ext y g) ▸ key_slot p r))
  change Level.row x n (key p q).2 = Level.row x n (key p r).2 at b
  simp [b,g] at t

theorem dark_le (u : rank p q = rank p r) (a : i ∈ Body p q) (b : i ∈ Body p r) :
    shade p q = shade p r := by
  rcases le_total (top q) (top r) with e|e
  · exact (same_rank (of_inter a b u e).2.2 u).2
  exact (same_rank (of_inter b a u.symm e).2.2 u.symm).2.symm

theorem low (p : Level.Sound n x) (i : Fin n) (k : ℕ) :
    #((height p i).filter fun q => dark p q ≤ k) ≤ 2*(k+1) := by
  let s := (height p i).filter fun q => dark p q ≤ k
  let a : s → Bool × Fin (k+1) := fun q =>
    (pigment p q,⟨_,Nat.lt_succ_of_le (mem_filter.mp q.prop).2⟩)
  have t (q : s) : i ∈ Body p q := (mem_filter.mp (mem_filter.mp q.prop).1).2
  have y : Function.Injective a := by
    intro q r e
    have d : dark p q = dark p r := congrArg (fun z => z.2.val) e
    have b : pigment p q = pigment p r := congrArg Prod.fst e
    rcases le_total (top q.val) (top r.val) with l|l
    · exact Subtype.ext (injection (t q) (t r) l d b)
    exact Subtype.ext ((injection (t r) (t q) l d.symm b.symm).symm)
  simpa using Fintype.card_le_of_injective a y

end NR15.Flag.Aux.Ridge

