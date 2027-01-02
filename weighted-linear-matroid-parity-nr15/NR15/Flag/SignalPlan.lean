import NR15.Flag.WarmRewind
import NR15.Flag.WarmBoard
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {a : Fold.Panel F} {U : Type} {job : Reprice.Task U N} {f : Fin m → U}
    {q q₀ q₁ : Fold.Slot x}

variable {δ : ℝ} {C : Relay.Solver F} {A : Matrix (Fin N) (Fin N) F}
    {r : Profile a x job f} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {V : Publication F N (Fin m)}
    {ξ σ τ : Mem ℕ} {code : Epoch.Codes}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {E : Pullback F N} {Ψ : ℕ → Dual F (Fin N → F)}
    {alt : Alt A} {clock₀ cut : ℕ}
    {Y₀ : Fin N → Fin N → F} {P Q : Mix.Reg F N}
    {z₀ : Mem Card} {Z : TagTree.Array} {G L₀ L₂ : Grid F} {M₀ : Mix.Shelf}
    {seed : Chamber.Cell F N m}


namespace Signal

abbrev Plan (F : Type) := State F × ℕ × Mix.Shelf
abbrev Job (F : Type) :=
   Plan F × Bool × (Mix.Shelf × Mix.Shelf) × Grid F

def finishAt (v : Plan F) := v.1.1.1.1.2.1
def openAt (v : Plan F) := v.2.1
def capAt (v : Plan F) := v.1.1.2.2.1
def span (v : Plan F) : Ramp.Rack.Span :=
  (v.1.1.2.1,openAt v,finishAt v-openAt v)
def probes (v : Plan F) := Ramp.Rack.unionAt (span v)
def allRows (v : Plan F) := v.1.2.2.1.2.1
def allArms (v : Plan F) := v.1.2.2.1.2.2
def before (v : Plan F) := Mix.union (allRows v) v.2.2
def after (v : Plan F) := Mix.union (allRows v) (allArms v)
def transfer (v : Plan F) (d : Bool) :=
  if d then (after v,before v) else (before v,after v)

def ask (v : Plan F) (d : Bool) :=
  Ramp.query v.1.2.2.1.1 (allRows v) (openAt v) (finishAt v-openAt v) (capAt v) d v.1.1.2.2.2
def draft (a : Job F) : DualPass F :=
  let t := transfer a.1 a.2.1
  (ask a.1 a.2.1,(a.2.2.1,Mix.union t.1 (probes a.1),t.2),a.2.2.2)

structure Rate (v : Plan F) (b : ℝ) : Prop where
  one : 1 ≤ b
  breakdown : ∀ c, (Mix.tally (Ramp.Rack.batch (span v) c):ℝ) ≤ b
  shelf : ∀ c, ((Mix.get (probes v) c).1:ℝ) ≤ b
  rows : ∀ c, ((Mix.get (allRows v) c).1:ℝ) ≤ b
  short : ∀ c, ((Mix.get v.2.2 c).1:ℝ) ≤ b
  long : ∀ c, ((Mix.get (allArms v) c).1:ℝ) ≤ b
  entering : ∀ c, ((Mix.get (before v) c).1:ℝ) ≤ b
  exiting : ∀ c, ((Mix.get (after v) c).1:ℝ) ≤ b

variable {ι : Type} {T : ι → ℝ} (x : ι → Job F)
  (b : ∀ i, Rate (x i).1 (T i))
include b
theorem paid_draft :
    Paid F x (draft ∘ x) T := by
  have r : Budget T := fun i => (b i).one
  have p := Fixed.var.paid (F:=F) x r
  have u := (show Fixed F (fun a : Job F => span a.1) by circuit).paid x r
  have w := u.seq (Ramp.Rack.paid r (fun i => (b i).breakdown))
  have f : Paid F x (fun i => allRows (x i).1) T :=
    p.fst.fst.snd.snd.fst.snd.fst
  have g : Paid F x (fun i => before (x i).1) T :=
    (f.pair p.fst.snd.snd).seq (Mix.union_paid r (fun i => (b i).rows) (fun i => (b i).short))
  have h : Paid F x (fun i => after (x i).1) T :=
    (f.pair p.fst.fst.snd.snd.fst.snd.snd).seq
      (Mix.union_paid r (fun i => (b i).rows) (fun i => (b i).long))
  have t : Paid F x (fun i => transfer (x i).1 (x i).2.1) T :=
    (p.snd.fst.pair (g.pair h)).thenFixed (show Fixed F
      (fun a : Bool × Mix.Shelf × Mix.Shelf => if a.1 then (a.2.2,a.2.1) else (a.2.1,a.2.2))
      by circuit) r
  have y (i) (c : Bool) :
      ((Mix.get (transfer (x i).1 (x i).2.1).1 c).1:ℝ) ≤ T i := by
    unfold transfer; split
    · exact (b i).exiting c
    exact (b i).entering c
  have z := (t.fst.pair w).seq (Mix.union_paid r y (fun i => (b i).shelf))
  have q := (show Fixed F (fun a : Job F => ask a.1 a.2.1) by circuit).paid x r
  exact q.pair ((p.snd.snd.fst.pair (z.pair t.snd)).pair p.snd.snd.snd)

omit b in
def done (δ : ℝ) (a : Job F) (G : Grid F) (w : ℝ) :=
   (∃ u ≤ w, Rate a.1 u) ∧ (∃ t ≤ w, twoCost δ (draft a) t) ∧ G = twice (draft a)

omit b in
theorem paid_done (e : 0 < δ) : Bill F (done (F:=F) δ) := by
  apply Bill.uniform
  intro I a y P h
  choose u f g using fun i => (h i).1
  choose v k t using fun i => (h i).2.1
  exact (((paid_draft a g).mono f).seq ((paid_twice e t).mono k)).congr
    (fun i => (h i).2.2.symm)

end Signal
end NR15.Flag.Aux.Vessel

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {a : Fold.Panel F} {U : Type} {job : Reprice.Task U N} {f : Fin m → U}
    {q q₀ q₁ : Fold.Slot x}

variable {δ : ℝ} {C : Relay.Solver F} {A : Matrix (Fin N) (Fin N) F}
    {r : Profile a x job f} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {V : Publication F N (Fin m)}
    {ξ σ τ : Mem ℕ} {code : Epoch.Codes}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {E : Pullback F N} {Ψ : ℕ → Dual F (Fin N → F)}
    {alt : Alt A} {clock₀ cut : ℕ}
    {Y₀ : Fin N → Fin N → F} {P Q : Mix.Reg F N}
    {z₀ : Mem Card} {Z : TagTree.Array} {G L₀ L₂ : Grid F} {M₀ : Mix.Shelf}
    {seed : Chamber.Cell F N m}


namespace Signal


variable {B' : Mem (Mix.Reg F N)} {uid : Fin N → ℕ}
    {T₀ : Mem (Station.Node F N)} {D₀ : Mem (Station.Stroke F N)}
    {v : Plan F} {dir : Bool}
local notation "end₁" => (Ridge.finish p q)
local notation "rows₁" => (Ridge.rows p q)
local notation "entry₁" => (Signal.openAt v)
local notation "length₁" => (end₁-entry₁)
local notation "tape₁" => (Prod.fst (Prod.fst (Prod.snd (Prod.snd (Prod.fst v)))))
local notation "list₁" => (Prod.fst (Prod.snd (Prod.fst (Prod.fst v))))
local notation "pack₁" => (Station.Node.list ∘ T₀)
local notation "time₁" => ((Liner.rate K R h S p q : ℕ):ℝ)

structure Passage (δ : ℝ) (p : Level.Sound N x) (q : Fold.Slot x)
    (K R h S L J l : ℕ) (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (T₀ : Mem (Station.Node F N)) (D₀ : Mem (Station.Stroke F N))
    (B' : Mem (Mix.Reg F N)) (v : Plan F) : Prop where
  cost : Chamber.Means δ p K R h S L J l
  height : 6*(Ridge.finish p q+1) ≤ S*h
  book : Ramp.Stored p q K J l (Ridge.finish p q) s uid T₀ D₀
    v.1.2.2.1.1 (allRows v) (allArms v)
  index : Ramp.Directory p q K J l s uid v.1.1.2.1 B'
  short : Mix.Same v.2.2 (Mix.Pack.shelf (openAt v,Station.Node.list ∘ T₀))
  arrive : ∀ i < Ridge.finish p q,
    Moor.incoming s uid T₀ D₀ i (i+1) ≤ B' i
  fields : finishAt v = Ridge.finish p q ∧ capAt v = S*h ∧ v.1.1.2.2.2 = l
  moves : openAt v < Ridge.finish p q

namespace Passage
variable (a₁ : Passage δ p q K R h S L J l s uid T₀ D₀ B' v)
include a₁

theorem asks (d : Bool) :
    ask v d = Ramp.query tape₁ (allRows v) entry₁ length₁ (S*h) d l := by
  rw [ask,a₁.fields.1,a₁.fields.2.1,a₁.fields.2.2]

theorem rack :
    Ramp.Rack.BatchBound p q list₁ entry₁ length₁ :=
  ⟨fun i h => a₁.index.small _ (by have := a₁.moves;omega)⟩

theorem unit : 18*J+111 ≤ S := by
  have := a₁.cost.work
  have := a₁.cost.level
  omega

theorem arm {b : Mix.Shelf} (e : t ≤ end₁)
     (m : Mix.Same b (Mix.Pack.shelf (t,pack₁))) (c : Bool) :
     (Mix.get b c).1 ≤ (18*J+2)*rows₁ c := by
  rw [m.size c Mix.classify_orderly]
  exact (Mix.cabinet_size (a₁.book.sequence.flags c) e).trans
    (a₁.book.limits.atStart (d:=Ramp.query tape₁ (allRows v) 0 end₁ 0 false l) e)

theorem bundled {b : Mix.Shelf} (e : t ≤ end₁)
     (m : Mix.Same b (Mix.Pack.shelf (t,pack₁))) (c : Bool) :
     (Mix.get (Mix.union (allRows v) b) c).1 ≤ (18*J+3)*rows₁ c := by
  refine (Ramp.Pocket.joined _ _ _).trans
    ((Nat.add_le_add (a₁.book.width c) (a₁.arm e m c)).trans ?_)
  exact le_of_eq (by ring)

theorem moved (d c : Bool) :
    (Mix.get (transfer v d).1 c).1 ≤ (18*J+3)*rows₁ c ∧
    (Mix.get (transfer v d).2 c).1 ≤ (18*J+3)*rows₁ c := by
  have f := a₁.bundled a₁.moves.le a₁.short c
  have g := a₁.bundled le_rfl a₁.book.same c
  cases d
  · exact ⟨f,g⟩
  exact ⟨g,f⟩

theorem enough (c : Bool) :
    Mix.tally (Ramp.Rack.batch (span v) c) ≤ 108*rows₁ c ∧
    (Mix.get (probes v) c).1 ≤ 108*rows₁ c := by
  have g : entry₁ + length₁ ≤ end₁ := (Nat.add_sub_of_le a₁.moves.le).le
  have h := Ramp.band_le (p:=p) (q:=q) g c
  rw [probes,span,a₁.fields.1]
  exact ⟨(a₁.rack.price c).trans (by omega),(a₁.rack.size c).trans (by omega)⟩

theorem source (d : Bool) :
    Cloth.Local S rows₁ (Mix.union (transfer v d).1 (probes v)) := by
  refine ⟨fun c => (Ramp.Pocket.joined _ _ _).trans
    ((Nat.add_le_add (a₁.moved d c).1 (a₁.enough c).2).trans ?_)⟩
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ a₁.unit

theorem target (d : Bool) : Cloth.Local S rows₁ (transfer v d).2 :=
  ⟨fun c => (a₁.moved d c).2.trans (Nat.mul_le_mul_right _ (by have := a₁.unit;omega))⟩

theorem rate : Rate v time₁ := by
  have pay {i c} (e : i ≤ S*rows₁ c) : (i:ℝ) ≤ time₁ := by
    apply Nat.cast_le.mpr
    apply Liner.piece a₁.cost
    apply e.trans
    exact (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ a₁.cost.depth) (Ridge.large p q c)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have enough := a₁.unit
  exact ⟨Nat.one_le_cast.mpr (Liner.unit a₁.cost),
    fun c => pay ((a₁.enough c).1.trans (Nat.mul_le_mul_right _ (by omega))),
    fun c => pay ((a₁.enough c).2.trans (Nat.mul_le_mul_right _ (by omega))),
    fun c => pay ((a₁.book.width c).trans (Nat.le_mul_of_pos_left _ a₁.cost.scale.pos)),
    fun c => pay ((a₁.arm a₁.moves.le a₁.short c).trans (Nat.mul_le_mul_right _ (by omega))),
    fun c => pay ((a₁.arm le_rfl a₁.book.same c).trans (Nat.mul_le_mul_right _ (by omega))),
    fun c => pay ((a₁.moved false c).1.trans (Nat.mul_le_mul_right _ (by omega))),
    fun c => pay ((a₁.moved false c).2.trans (Nat.mul_le_mul_right _ (by omega)))⟩
end Passage
end Signal
end NR15.Flag.Aux.Vessel
