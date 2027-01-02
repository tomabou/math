import NR15.Tier.SliceForm
import NR15.Tier.SiteWires
/-! The compressed numerical directory includes the mandatory
parity wire in every component. Every ordinary slot retains the
same owner as its two ends. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Partial
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset
open GridOp NR53.Front NR53.Phys.Bands NR53.Phys.Bands.Level
variable {F : Type} [Field F] [DecidableEq F]
variable {r h n b m : ℕ} {M : Rects F}
  {d : Fin b ↪ Fin h} {f : Fin m ↪ Fin n}
  {D U : Mem ℕ}


variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D₀ : Trail V} {x : Cabinet F} {g : E → Key n}
  {ρ : Fin n → Fin n} {M₀ : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {j : Fin n} {e : Fin (directory x).1 ≃ E}
  {l : Fin b ↪ Fin ((directory x).1+1)}


def holds (T : Board F (Fin n) E V) (x : Cabinet F) (j : Fin n) (v : Extended V) : Prop :=
  family T (currentPin n x) v = none ∨ family T (currentPin n x) v = some j

variable (u : Print.Effective x T D₀ g ρ M₀)
  (a : Sector.Owned T (currentPin n x) j f (l.trans (Print.order e).toEmbedding))

include u a

theorem named (i : Fin ((directory x).1+1)) (y : Bool) :
    holds T x j ((Print.book x T).names.extra (Print.order e i) y) ↔ i ∈ Set.range l := by
  have z : i ∈ Set.range l ↔
      Print.order e i ∈ Set.range (l.trans (Print.order e).toEmbedding) := by
    refine ⟨fun ⟨k,v⟩ => ⟨k,congrArg (Print.order e) v⟩,?_⟩
    exact fun ⟨k,v⟩ => ⟨k,(Print.order e).injective v⟩
  rw [z]
  cases h : Print.order e i with
  | none => exact iff_of_true (Or.inl (by cases y <;> rfl)) a.shade
  | some t =>
    rw [a.end_at u.valid t y]
    change (some _ = none ∨ some (currentPin n x (T.anchor (T.names.extra t y))) = some j) ↔ _
    simp

theorem excludes (i : Fin ((directory x).1+1)) (p : i ∉ Set.range l)
    (v : Extended V) (w : holds T x j v) :
    (Print.book x T).mat ((Print.book x T).names.extra (Print.order e i) true) v = 0 := by
  by_contra m
  apply p
  apply (named u a i true).mp
  unfold holds Print.book
  rw [← own_step u.valid (inset u.trace) (entries n x) (Print.order e i) v m]
  exact w

theorem cover (c : Print.Full x g e) (s : Simple (Print.book x T)) :
    Cover (Reader.prepare (Print.file x)).2 l f := by
  have y := Reader.printed u c
  refine ⟨y.sys.symm ▸ s.nonsingular (Print.order e),?_,?_⟩
  · intro i p k
    change block _ _ (Reader.prepare (Print.file x)).2.1 i (l k) = _
    rw [y.sys]
    exact excludes u a i p _ ((named u a _ false).mpr (Set.mem_range_self k))
  intro i p k
  change block _ _ (Reader.prepare (Print.file x)).2.2.1 i (f k) = _
  rw [y.data]
  change -(Print.book x T).mat _ _ = 0
  refine neg_eq_zero.mpr (excludes u a i p _ (Or.inr ?_))
  change some (currentPin n x (T.anchor (T.names.first (f k)))) = some j
  rw [u.valid.original,(a.original _).mp (Set.mem_range_self k)]

end NR15.Tier.Wire.Partial
