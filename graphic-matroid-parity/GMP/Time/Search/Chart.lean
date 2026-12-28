import GMP.Time.Search.Boundary
import UMP.HIConstructRun

/-!
# Persistent physical codes

Unlabeled entrances, including inherited buds, have exactly one
original unit. Known names refer only to input units, on their own
side. Every code of an already labeled vertex survives the next
mutation unchanged.
-/

namespace GMP.Search.Physical

open UMP UMP.HI GMP.Graphic

variable {V : Type} {c : Config V} {s t : State V Bit} {d : Step2 V} {x y b z : V}
  {M : V → V → Bit} {p q : V → Code V}

def Uses (u : Code V) (z : V) := u.1 = some z ∨ u.2 = some z

@[simp] theorem uses_nil : ¬Uses nil z := by simp [Uses,nil]
@[simp] theorem uses_unit : Uses (unit x) z ↔ x = z := by simp [Uses,unit]

theorem uses_both {u v : Code V} (h : Uses (both u v) z) : Uses u z ∨ Uses v z :=
  h.imp Or.inl Or.inl

structure Chart (c : Config V) (M : V → V → Bit) (s : State V Bit) (p : V → Code V) : Prop where
  sound : Sound M s.A s.block p
  pending : ∀ x, s.labeled x = false → ∃ z, p x = unit z
  unknown : ∀ x, s.known x = false → p x = unit x
  side : ∀ x z, Uses (p x) z → c.base z = c.base x
  origin : ∀ x, s.known x = true → ∀ z, Uses (p x) z → c.real z = true

/-- Witness of a transition including persistence at the older labels. -/
structure Advances (c : Config V) (M : V → V → Bit)
    (s t : State V Bit) (p q : V → Code V) : Prop where
  chart : Chart c M t q
  fixed : ∀ x, s.labeled x = true → q x = p x
  mono : ∀ x, s.labeled x = true → t.labeled x = true

theorem Advances.trans {u : State V Bit} {r : V → Code V}
    (a : Advances c M s t p q) (b : Advances c M t u q r) : Advances c M s u p r :=
  ⟨b.chart,fun x h => (b.fixed x (a.mono x h)).trans (a.fixed x h),
    fun x h => b.mono x (a.mono x h)⟩

theorem Chart.real (a : Chart c M s p) (old : s.known x = true ∨ c.real x = true)
    (use : Uses (p x) z) : c.real z = true := by
  cases h : s.known x with
  | true => exact a.origin _ h z use
  | false =>
    rw [a.unknown x h,uses_unit] at use
    exact use ▸ old.resolve_left (by simp [h])

theorem Chart.static (a : Chart c M s p)
    (num : t.A = s.A)
    (block : ∀ x y, s.block x = s.block y → t.block x = t.block y)
    (known : ∀ x, s.known x = true → t.known x = true)
    (added : ∀ x, t.known x = true → s.known x = true ∨ c.real x = true)
    (mono : ∀ x, s.labeled x = true → t.labeled x = true) :
    Advances c M s t p p := by
  refine ⟨⟨num.symm ▸ a.sound.coarsen block,?_,?_,a.side,
    fun x h _ u => a.real (added x h) u⟩,fun _ _ => rfl,mono⟩
  · intro x h
    exact a.pending x (Bool.eq_false_iff.mpr (mt (mono x) (by simp [h])))
  · intro x h
    exact a.unknown x (Bool.eq_false_iff.mpr (mt (known x) (by simp [h])))

variable [DecidableEq V]

theorem initial (c : Config V) (M : V → V → Bit) : Chart c M (c.start M) unit where
  sound := start _ _
  pending x _ := ⟨x,rfl⟩
  unknown _ _ := rfl
  side _ _ h := congrArg c.base (uses_unit.mp h).symm
  origin := by simp [Config.start]

/-- Local properties of one actual insertion. These properties refer
to the old and new label flags and blocks, with no assumptions about
the physical representation. -/
structure Insertion (c : Config V) (s t : State V Bit) (d : Step2 V) (b : V) : Prop where
  ok : d.Valid c.base s.A
  two : d.Two s.A d.g b
  whole : Whole d s.block
  matrix : t.A = d.after s.A
  block : ∀ x y, s.block x = s.block y → t.block x = t.block y
  joined : ∀ x y, d.inside x = true → d.inside y = true → t.block x = t.block y
  known : ∀ x, s.known x = true → t.known x = true
  added : ∀ x, d.old x → t.known x = true → s.known x = true ∨ c.real x = true
  marked : ∀ x, d.inside x = true → t.known x = true
  mono : ∀ x, s.labeled x = true → t.labeled x = true
  fresh : ∀ x, s.labeled x = true → d.old x
  tip : t.labeled d.tip = true
  heads : ∀ x, d.inside x = true → Adj s.A x d.c → s.labeled x = false ∧ t.labeled x = true

namespace Insertion

variable (e : Insertion c s t d b) (a : Chart c M s p)

include e a

theorem clean : Clean d s.A p := by
  intro x inside touch
  obtain ⟨z,h⟩ := a.pending _ (e.heads _ inside touch).1
  rw [h]
  rfl

theorem hold (label : s.labeled x = true) : patch d M p b x = p x := by
  cases hx : d.inside x with
  | false => exact patch_out e.ok hx
  | true =>
    apply unchanged e.ok a.sound e.whole (e.fresh _ label)
    exact fun touch => Bool.noConfusion (label.symm.trans (e.heads x hx touch).1)

theorem pending (un : t.labeled x = false) : ∃ z, patch d M p b x = unit z := by
  have former := a.pending _ (Bool.eq_false_iff.mpr (mt (e.mono x) (by simp [un])))
  cases hx : d.inside x with
  | false =>
    rw [patch_out e.ok hx]
    exact former
  | true =>
    by_cases hb : x = d.bud
    · rw [hb,patch_bud]
      exact a.pending _ (e.heads _ e.ok.gone e.ok.arc.symm).1
    have ht : x ≠ d.tip := fun eq => Bool.noConfusion (e.tip.symm.trans (eq ▸ un))
    have no : ¬Adj s.A x d.c := fun h =>
      Bool.noConfusion (un.symm.trans (e.heads _ hx h).2)
    rw [unchanged e.ok a.sound e.whole ⟨hb,ht⟩ no]
    exact former

theorem unknown (un : t.known x = false) : patch d M p b x = unit x := by
  have out := Bool.eq_false_iff.mpr (mt (e.marked x) (by simp [un]))
  rw [patch_out e.ok out]
  exact a.unknown _ (Bool.eq_false_iff.mpr (mt (e.known x) (by simp [un])))

theorem source (use : Uses (patch d M p b x) z) :
    (d.old x ∧ Uses (p x) z) ∨ (c.base x = c.base d.g ∧ Uses (p d.g) z) := by
  by_cases hb : x = d.bud
  · rw [hb,patch_bud] at use
    exact .inr ⟨by rw [hb,e.ok.sideB,e.ok.sideG],use⟩
  by_cases ht : x = d.tip
  · rw [ht,patch_tip e.ok] at use
    exact (uses_nil use).elim
  by_cases hg : x = d.g
  · rw [hg,patch_g e.ok] at use
    exact (uses_nil use).elim
  rw [patch_old ⟨hb,ht⟩ hg] at use
  split at use
  · next h =>
    obtain ⟨rfl,hs⟩ := h
    rcases uses_both use with u|u
    · exact .inl ⟨⟨hb,ht⟩,u⟩
    have n := e.ok.bip.flip ((shift_iff e.ok a.sound e.whole).mp hs).2.2
    have k := e.ok.bip.flip e.ok.arc.symm
    exact .inr ⟨by cases h1 : c.base x <;> cases h2 : c.base d.g <;> grind,u⟩
  · exact .inl ⟨⟨hb,ht⟩,use⟩

theorem advance : Advances c M s t p (patch d M p b) := by
  refine ⟨⟨?_,fun _ => e.pending a,fun _ => e.unknown a,?_,?_⟩,fun _ => e.hold a,e.mono⟩
  · rw [e.matrix]
    exact a.sound.advance e.ok e.whole e.two (e.clean a) e.block e.joined
  · intro x z use
    rcases e.source a use with ⟨_,u⟩|⟨eq,u⟩
    · exact a.side _ _ u
    · exact (a.side _ _ u).trans eq.symm
  · intro x k z use
    rcases e.source a use with ⟨old,u⟩|⟨_,u⟩
    · exact a.real (e.added x old k) u
    · exact a.real (e.added _ e.ok.old_g (e.marked _ e.ok.gone)) u

end Insertion
end GMP.Search.Physical

