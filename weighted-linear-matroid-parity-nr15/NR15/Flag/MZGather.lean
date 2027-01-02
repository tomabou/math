import NR15.Flag.MZEncode
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate

open NR53 NR15.Run Finset NR53.Postorder NR53.Wedge.Spin.Deferred.Ledger
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*}
  {T : ι → ℝ} {k l i n m t o : ℕ}
local notation "pt" => NR53.Postorder.Split.cut

namespace Seed
variable {z : Seed F} {D : Split.Table} {μ : Mem ℕ}

theorem number (u : i < n) (t : ℕ) :
    (t*n+i)/n = t ∧ (t*n+i)%n = i := by
  rw [Nat.mul_comm t n,Nat.mul_add_div (show 0 < n by omega),Nat.div_eq_of_lt u,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt u]
  exact ⟨rfl,rfl⟩

theorem address (b : t < z.bands.1) (h : i < z.width) :
    z.rewrite (t*z.width+i) = z.addr (t*z.width+z.next i) := by
  have y : t*z.width+i < z.widths := by
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ b)
    rw [Nat.succ_mul]; omega
  rw [rewrite,tab_in _ _ y,source,(number h t).1,(number h t).2]

theorem flat (D n i k : ℕ) (h : i < n) (key : ℕ → ℕ) :
    (Bag.gather key (fun j => j%n) (D*n) k).mem i ↔
      ∃ t < D, key (t*n+i) = k := by
  rw [Bag.read]
  constructor
  · rintro ⟨j,b,a,l⟩
    refine ⟨j/n,(Nat.div_lt_iff_lt_mul (show 0 < n by omega)).mpr b,?_⟩
    rwa [←l,mul_comm,Nat.div_add_mod]
  rintro ⟨t,u,w⟩
  refine ⟨_,?_,w,(number h t).2⟩
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ u)
  rw [Nat.succ_mul]; omega

structure Band (D : Split.Table) (t k : ℕ) : Prop where
  valid : t < D.1
  low : pt D t ≤ k
  high : k < pt D (t+1)

open NR53.Contacts.Remap.Runs
variable (c : Blocks m μ D) (u : Band D t k)
include c u

theorem Band.unique (b : Band D l k) : l = t := by
  rcases lt_trichotomy l t with o|o|o
  · exact (b.high.not_ge ((c.mono o u.valid.le).trans u.low)).elim
  · exact o
  · exact (u.high.not_ge ((c.mono o b.valid.le).trans b.low)).elim

theorem Band.bound : k < m := u.high.trans_le (c.upper u.valid)

theorem Band.first : (Bag.gather (pt D) id D.1 k).1 ≠ 0 ↔ pt D t = k := by
  constructor
  · intro y
    obtain ⟨j,g,e,h⟩ := (Bag.read _ _ D.1 k _).mp
      ⟨0,Nat.pos_of_ne_zero y,rfl⟩
    have q : Band D j k := ⟨g,e.le,e.symm.trans_lt (c.step j g)⟩
    rwa [Band.unique c u q] at e
  intro h
  obtain ⟨j,b,_⟩ := (Bag.read (pt D) id D.1 k t).mpr ⟨t,u.valid,h,rfl⟩
  omega

theorem Band.pick (x : ℕ → ℕ) :
    (∃ j < D.1, (if pt D j ≤ x j ∧ x j < pt D (j+1) then x j else m) = k) ↔
    x t = k := by
  constructor
  · rintro ⟨j,e,w⟩
    split at w
    next h =>
      have h₀ : Band D j k := ⟨e,h.1.trans w.le,w.symm.trans_lt h.2⟩
      rwa [Band.unique c u h₀] at w
    next => exact ((Band.bound c u).ne w.symm).elim
  intro h
  exact ⟨t,u.valid,(ite_eq_left (by rw [h];exact ⟨u.low,u.high⟩)).trans h⟩

omit c u
variable (v : Blocks z.depth μ z.bands) (b : Band z.bands t k)
include v b

theorem joins (h : i < z.width) :
    (z.bundle.joins k).mem i ↔ z.board.grid z.bands t (z.next i) = k := by
  rw [show z.bundle.joins = Bag.gather (z.key (z.board.grid z.bands))
    (fun j => j%z.width) (z.bands.1*z.width) from rfl,flat _ _ _ _ h]
  simp only [key,fun j => (number h j).1,fun j => (number h j).2]
  exact Band.pick v b (fun j => z.board.grid z.bands j (z.next i))

theorem edits (h : i < z.width) :
    (z.bundle.edits k).mem i ↔ z.addr (t*z.width+z.next i) = k := by
  rw [show z.bundle.edits = Bag.gather z.position
    (fun j => j%z.width) (z.bands.1*z.width) from rfl,flat _ _ _ _ h]
  simp only [position,source,fun j => (number h j).1,fun j => (number h j).2]
  exact Band.pick v b (fun j => z.addr (j*z.width+z.next i))

end Seed

namespace Seed
variable {μ : Mem ℕ} (z : Seed F) (v : Contacts.Remap.Runs.Blocks z.depth μ z.bands)
include v

theorem flags (h : i < z.width) (u : Band z.bands t k)
    (lo : pt z.bands t ≤ z.board.grid z.bands t (z.next i)) :
    z.bundle.flags (z.bundle.record k) k i = true ↔ z.board.grid z.bands t (z.next i) ≤ k := by
  obtain ⟨b,y,x⟩ := u
  induction k,y using Nat.le_induction with
  | base =>
    let k := pt z.bands t
    have u : Band z.bands t k := ⟨b,le_rfl,x⟩
    have a := joins v u h
    have e : (z.bundle.resets k).1 ≠ 0 := (Band.first v u).mpr rfl
    have f := Bag.formed (z.bundle.joins k) i (z.bundle.enter (z.bundle.record k) k)
      (fun _ => true)
    by_cases j : (z.bundle.joins k).mem i
    · exact iff_of_true (f.1 j) (a.mp j).le
    have d : z.bundle.enter (z.bundle.record k) k = fun _ => false := ite_eq_right e
    exact iff_of_false (by change z.bundle.flags (z.bundle.record k) k i ≠ true
                           rw [Bundle.flags,f.2 j,d]; exact Bool.false_ne_true)
      (fun m => j (a.mpr (le_antisymm m lo)))
  | succ k p ih =>
    have u : Band z.bands t (k+1) := ⟨b,by omega,x⟩
    have a := joins v u h
    have e : (z.bundle.resets (k+1)).1 = 0 := by
      by_contra q; have := (Band.first v u).mp q; omega
    have f := Bag.formed (z.bundle.joins (k+1)) i (z.bundle.enter (z.bundle.record (k+1)) (k+1))
      (fun _ => true)
    by_cases j : (z.bundle.joins (k+1)).mem i
    · exact iff_of_true (f.1 j) (a.mp j).le
    have d : z.bundle.enter (z.bundle.record (k+1)) (k+1) =
        z.bundle.flags (z.bundle.record k) k := by
      rw [Bundle.enter,ite_eq_left e,Nat.add_sub_cancel,z.bundle.read _ _ (Nat.lt_succ_self _)]
    rw [Bundle.flags,f.2 j,d,ih (by omega)]
    have := mt a.mpr j
    omega

theorem mark (h : i < z.width) (u : Band z.bands t k)
    (lo : pt z.bands t ≤ z.board.grid z.bands t (z.next i)) :
    (z.transform.2.1.2 k).2.2.2.2 i = true ↔ z.board.grid z.bands t (z.next i) ≤ k := by
  unfold transform
  dsimp only
  rw [z.bundle.read _ _ (Band.bound v u)]
  exact z.flags v h u lo

end Seed
end NR15.Flag.Macro.Migrate
