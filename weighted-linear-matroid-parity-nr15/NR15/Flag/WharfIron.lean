import NR15.Flag.WharfProtect
import NR15.Flag.IronPhase
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']

variable (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')

    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k}
    (a₀ : Relation z k z' k' σ I)


open Bundle NR15.Root.Flag
variable {J : Relay.Solver F}
    {addr : Cells d → ℕ}
    {K₀ : ChildrenAt z k → ℕ} {tag : L → ℕ}
    {n : ℕ} {X : Packet} {V : Roster.Sheet F} {μ : Mem ℕ} {A₀ : TagTree.Array}
    (c : Core J d u addr K₀ tag n X V μ A₀)


open NR15.Flag.Numerical
namespace Core.View
variable [Nonempty (Wing d u)] (b : View d u addr n V)

    {E : Pullback F N} {uid : Fin N → ℕ} {δ : Sluice.Entry F}
    {t₀ t₁ : ℤ}
    {a₁ : Mem F}
    {alt : Alt A} (h₀ : Tide x A τ f pay s Y alt E 0)
    (v₀ : Level.Sound N x)
    {W : Fin N → Fin N → F} {Z : ∀ l, Fin (d l).n → Fin N → F}
    (ws : ∀ l : ChildrenAt z k, Physical x s (g+1) (z.hubs.hub l.val) W)
    (arms : ∀ l : ChildrenAt z k, Under x (g+1) (z.hubs.hub l.val) s (d l) (Z l))
    (receipt : Core.Arrived q K₀ tag X μ A₀ b)


open Crossing
variable {y₀ : Wharf.Form F} {v₀' : ChildrenAt z k → ℕ} {k₀ : ℕ}
    {B C : Station.Node F N} {D₀ : Station.Stroke F N}
    (shape : Wharf.Spec y₀ d v₀' u k₀)
    (lbl : addr = Wharf.addr y₀ d v₀')
    (pivot : δ.2.2.1 = Wharf.pin y₀.2)
local notation "event₀" => (heavyStroke x E g d u addr W Z t₀ δ V a₁ n)
include shape lbl pivot

theorem protected_heavy (w : Station.Step s uid B event₀ C)
    (live : support B.list false ⊆ Zone.arms (Wharf.N y₀.2) k₀)
    (l : B.base = Wharf.beginAt y₀.2)
    (hh : C.base ≤ B.base + 2*Wharf.N y₀.2)
    (act : C.list = Bundle.issued (Bundle.delivery V n (h (R.hub k)).1)) :
    Station.Safe (Wharf.N y₀.2) k₀ B event₀ C := by
  apply w.safe live
  · intro i a b
    rw [l] at hh a
    exact shape.reserve a (b.trans_le hh)
  · intro c
    apply Set.Subset.trans _ Set.subset_union_right
    rw [act];exact Set.Subset.rfl
  · change ¬Zone.Quiet _ δ.2.2.1
    rw [pivot];exact shape.pin_noise
  · rintro _ _ _ ⟨l,j,ne,_,rfl,rfl⟩
    rw [lbl]
    exact shape.side l ne j
  · rintro _ _ ⟨l,rfl,rfl⟩
    change ¬Zone.Quiet _ _ ∧ _ < δ.2.2.1
    rw [lbl,pivot]
    exact shape.branch l
  exact fun _ _ _ _ _ _ p => p.elim

include r
theorem joins_heavy
    (slot : B.chart.dom = Level.cell x (g+1) (z.hubs.hub u.val))
    (mark : D₀.pivot = z.hubs.hub u.val)
    (label : Station.named D₀ = Wharf.last y₀.2)
    (live : Wharf.last y₀.2 ≠ 0) : Station.Joined B D₀ event₀ := by
  have e : Station.named event₀ = Wharf.pin y₀.2 := pivot
  constructor
  · rw [e,label]
    exact shape.lower.trans_le ((shape.lift u).1.trans (shape.lift u).2.le)
  rintro _ _ ⟨l,rfl,rfl⟩
  rw [lbl,slot,mark,label]
  by_cases h : l = u
  · subst l
    refine .inl ⟨r.calendar.enters r.positive _,rfl,?_⟩
    change Wharf.hub _ _ = _
    rw [Wharf.hub,ite_eq_left ⟨shape.chosen.symm,live⟩]
  right
  refine ⟨fun p => h (Subtype.ext ?_), (shape.links l).resolve_left (fun m => h m.1)⟩
  exact ((r.calendar.child r.positive l _).mp
    (r.calendar.enters r.positive l)).symm.trans ((r.calendar.child r.positive u _).mp p)

end Core.View
end NR15.Flag.Aux
