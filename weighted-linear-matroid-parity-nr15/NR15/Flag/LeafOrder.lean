import NR15.Flag.LeafWitness

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m o r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool}  {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}

open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
namespace Bound

open Front.Look

open Phys.Bands
namespace AxisPolicyAt
variable {B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {k : Fin n} {q : Fin n → ℤ} {ρ₀ : ℕ → Fin n → ℕ} {base : Mem ℕ}
variable (e : Refill.Tops x E root π q o α B P f G) (u₀ : StatusAt x o α)
    (w : (Refill.tag x n).Known o α.zone π q s l j v₀ B')
    (d : Restitch.Ordering x n ρ₀) (z : Respects α.zone (ρ₀ (o+1)) base)
section
include e u₀

theorem live_mass (c : k ∈ centers f α.zone) (pos₀ : 0 < (x.pile n o k).2.1)
    (i : Fin n) (u : i ∈ Reader.part f k) :
    Restitch.extent x n i o = (Reader.part f k).ncard := by
  have m := u₀.part e c
  apply m.exact_mass i u
  have r : k ∈ Reader.part f k := c.2
  cases m.tier with
  | more _ _ y => exact y _ u
  | flat _ _ y => exact ((y _ r).symm.not_lt pos₀).elim

theorem outside_size (c : k ∈ centers f α.zone)
    (u : α.zone.ncard < 2*(Reader.part f k).ncard)
    (h : i ∈ α.zone) (r : i ∉ Reader.part f k) :
    Restitch.extent x n i o < (Reader.part f k).ncard ∧ 2*Restitch.extent x n i o ≤ α.zone.ncard := by
  have b := e.split.inside i h
  have a : Disjoint (Reader.part f k) (Reader.part f (f i)) := by
    apply Set.disjoint_left.mpr
    intro y m z
    exact r ((show f y = f i from z).symm.trans m)
  have t : Reader.part f k ∪ Reader.part f (f i) ⊆ α.zone :=
    Set.union_subset (fun _ y => e.split.closed c y) (fun _ y => e.split.closed b y)
  have l := Set.ncard_mono t
  rw [Set.ncard_union_eq a] at l
  have t₀ := (u₀.part e b).mass i rfl
  omega

include w
theorem stays_late (c : k ∈ centers f α.zone) (pos₀ : 0 < (x.pile n o k).2.1) (r : i ∈ Reader.part f k) :
    LateAt x n o i ↔ α.zone.ncard < 2*(Reader.part f k).ncard := by
  have h : Selected x n o i := (w.area i).mpr (e.split.closed c r)
  have t : {k | Selected x n o k} = α.zone := Set.ext w.area
  rw [LateAt,and_iff_right h,t,live_mass e u₀ c pos₀ _ r]

include d z
theorem relative (c : k ∈ centers f α.zone) (pos₀ : 0 < (x.pile n o k).2.1) :
    Respects (Reader.part f k) (ρ₀ o) base := by
  intro i hi l hl r
  exact z _ (e.split.closed c hi) _ (e.split.closed c hl)
    (d.same o w.valid i l ((stays_late e u₀ w c pos₀ hi).trans (stays_late e u₀ w c pos₀ hl).symm) r)

theorem late_child (c : k ∈ centers f α.zone) (pos₀ : 0 < (x.pile n o k).2.1)
    (u : α.zone.ncard < 2*(Reader.part f k).ncard)
    (r : i ∈ Reader.part f k) {b : Fin n} (h : b ∈ α.zone)
    (l : base i.val ≤ base b.val) : b ∈ Reader.part f k := by
  by_contra y
  have e₀ := (outside_size e u₀ c u h y).2
  have t : {k | Selected x n o k} = α.zone := Set.ext w.area
  have g : ¬LateAt x n o b := by
    intro m
    exact not_lt.mpr e₀ (t ▸ m.2)
  exact not_lt.mpr l (z b h i (e.split.closed c r)
    (d.later o w.valid b i g ((stays_late e u₀ w c pos₀ r).mpr u)))

theorem late_pivot (c : k ∈ centers f α.zone) (pos₀ : 0 < (x.pile n o k).2.1)
    (u : α.zone.ncard < 2*(Reader.part f k).ncard) (held : j ∈ α.zone)
    (r : i ∈ Reader.part f k) (a₀ : j ≠ i) (y : q j = q i) (nz : v₀ i ≠ 0) :
    j ∈ Reader.part f k ∧ (k = j ∨ base i.val < base j.val) := by
  have h := e.split.closed c r
  have p : x.price n o i = x.price n o j := by rw [(e.live h).price,(e.live held).price,y]
  have t : x.vectors o i.val = v₀ i :=
    (rectangle_in x.vectors w.valid i.isLt).symm.trans (congrFun w.row i)
  have g := d.best o w.valid j w.pin i ((w.area _).mpr h) p (t.trans_ne nz)
  have b : j ∈ Reader.part f k := by
    by_contra s
    exact (outside_size e u₀ c u held s).1.not_ge (live_mass e u₀ c pos₀ _ r ▸ g.1)
  refine ⟨b,?_⟩
  by_cases a₁ : favored x n j o
  · exact .inl (((u₀.part e c).flag _ b).mp a₁).1.1.symm
  have l₀ := (g.2 ((live_mass e u₀ c pos₀ _ r).trans (live_mass e u₀ c pos₀ _ b).symm)).2 a₁
  exact .inr (relative e u₀ w d z c pos₀ i r j b (lt_of_le_of_ne l₀
    (fun v₀ => a₀ (d.inj _ w.valid.le v₀).symm)))

end

/-! An actual saved frame satisfies both of the old-branch tests. Reversing the positive length recovers exactly the formation prices and popping recovers every used cell of the child. -/
section

include e w
theorem saved {h : Fin n → Pile F} (i : Fin n) (a : i ∈ α.zone)
    (g : Pile.Same (x.pile n (o+1) i) (h i)) :
    (h i).1 = l.toNat ∧
    Pile.top (h i) = ((x.pile n o i).1,(f i).val,offset j v₀ i,x.data o) ∧
    Pile.Same (x.pile n o i) (lower h i) := by
  rw [filled w a (e.live a).head] at g
  have p : 0 < (Pile.add (x.pile n o i) l.toNat (f i).val (offset j v₀ i) (x.data o) i.val).2.1 :=
    Nat.zero_lt_succ _
  exact ⟨g.len.symm,(g.last p).symm.trans (Pile.top_add _ _ _ _ _ _),
    (Pile.previous _ _ _ _ _ _).trans (g.prev p)⟩

include u₀
theorem certify (u : AxisPolicyAt x o α q) (pos : 0 < l) (held : j ∈ α.zone) :
    AxisPolicy x (o+1) α.zone j (stretch q j l) := by
  intro ρ d _ base z p₀ h prices same pivot t
  have old (i) (r : i ∈ α.zone) : rewind p₀ h j i = q i := by
    simp only [Look.rewind,Wedge.stretch,prices i r,(saved e w j held (same _ held)).1,
      Int.toNat_of_nonneg pos.le]
    split <;> ring
  have group (k) (c : k ∈ childAt h α.zone k) :
      k ∈ centers f α.zone ∧ childAt h α.zone k = Reader.part f k := by
    have a := c.2
    rw [(saved e w k c.1 (same _ c.1)).2.1] at a
    have y : f k = k := Fin.ext a
    have g : k ∈ centers f α.zone := y ▸ e.split.inside _ c.1
    refine ⟨g,?_⟩
    ext i
    constructor
    · rintro ⟨r,b⟩
      rw [(saved e w _ r (same _ r)).2.1] at b
      exact Fin.ext b
    intro u
    have b := e.split.closed g u
    refine ⟨b,?_⟩
    rw [(saved e w i b (same _ b)).2.1]
    exact congrArg Fin.val u
  cases t with
  | zero => trivial
  | succ t =>
    intro _
    refine ⟨?_,?_⟩
    · intro k c large useful i r
      obtain ⟨g,b⟩ := group k c
      rw [b] at large r ⊢
      have a := e.split.closed g r
      by_cases size : 1 < α.zone.ncard
      · have pos₀ : 0 < (x.pile n o k).2.1 := by
          have e₀ := (same k c.1).height
          rw [filled w c.1 (e.live c.1).head] at e₀
          have l₀ := useful size
          simp only [Pile.add] at e₀
          omega
        refine ⟨fun _ _ => late_child e u₀ w d z g pos₀ large r,?_⟩
        intro _ ne y nz
        rw [old _ held,old _ a] at y
        rw [(saved e w i a (same _ a)).2.1] at nz
        apply late_pivot e u₀ w d z g pos₀ large held r ne y
        simpa [Wedge.offset,axis,Ne.symm ne,ne] using nz
      have m := Set.ncard_le_one_iff_subsingleton.mp (le_of_not_gt size)
      exact ⟨fun _ x b _ => (m a b) ▸ r,fun _ ne => (ne (m held a)).elim⟩
    intro k c
    obtain ⟨g,b⟩ := group k c
    rw [b]
    by_cases pos₀ : 0 < (x.pile n o k).2.1
    · refine (u.part e g) ρ d w.valid.le base (relative e u₀ w d z g pos₀) _ _ ?_ ?_ pivot t
      · exact fun i r => old i (e.split.closed g r)
      exact fun i r => (saved e w _ (e.split.closed g r) (same _ (e.split.closed g r))).2.2
    apply Advised.empty
    exact (saved e w k c.1 (same _ c.1)).2.2.len.symm.trans
      ((e.past c.1).1.head.mpr (Nat.eq_zero_of_not_pos pos₀))

end


end AxisPolicyAt
end Bound
end NR53.Branched.Rescan.Period
