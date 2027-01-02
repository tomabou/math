import NR15.Flag.CassetteSave
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ramp
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Root NR15.Tier Station Station.Menu
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m M n t i j k l h r o e L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {U : Type} {Y : Publication F N (Fin m)} {τ : Reprice.Task U N} {f : Fin m → U}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} {alt : NR53.Skew.Alt A}
    {a b : Chamber.Cell F N m} {V : Page F} {D : Stroke F N}
    {B C : Station.Node F N}

variable {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Stroke F N}
    {W : Mem (Page F)}

open Ridge
variable {X Y₀ : Debt.Rule} {α β M₀ : ℕ}
    {T T' : Tape F} {T₁ : ℕ → Station.Node F N} {D₁ : ℕ → Stroke F N}
    {δ : ℝ}

variable {a₀ a₁ b₀ b₁ ξ ξ₁ : Mix.Shelf} {H P Q : Mix.Reg F N}
    {G : Grid F} {B₀ : Mix.Form F N}

variable {D₂ : ℕ → Stroke F N} {T₂ : ℕ → Station.Node F N}
    {T'' : Tape F} {u : ℕ}
    (z : Chamber.Means δ p K R h S L J l)

open Cassette
variable {B' : Mem (Mix.Reg F N)}

variable {w : Cassette.Record F} {out : Hearth.Seal F} {tag : Cassette.History F}
    {ξ₀ : Mem ℕ} {M₀ : Ids} {d : Bool} {Ψ : ℕ → Dual F (Fin N → F)}
    {Z : TagTree.Array} {S₀ : Finset (Fin N)}

local notation "uid₀" => (fun i : Fin N => ξ₀ i.val)
local notation "arg₀" => ((((n,Level.count x,ξ₀,M₀),w),out,tag) : Cassette.Request F)
local notation "state₀" => (Cassette.add arg₀)
local notation "next₁" => (store T₀ (n+1) C)
local notation "effect₁" => (store D₀ n D)

variable (v : Recorded p q K J l n s ξ₀ B' T₀ D₀ w)
    (e₀ : Chamber.Done s (fun i => ξ₀ i.val) E Y τ f p q₀ K J l a b D V Z k Ψ d out)
    (loc : Ridge.under p q q₀)
    (time : n = Ridge.start p q₀ + i) (slot : i < Ridge.width q₀)
    (jump : Fit x E (T₀ n) a b C)
    (chain : 0 < n → Joined (Chamber.node x E a) (D₀ (n-1)) D)
    (b₂ : n < Ridge.finish p q)
    (opened : Foam.Adds s ξ₀ (Chamber.node x E a).chart.dom D (B' n))
    (listed : Fold.Names M₀ S₀)
    (cut : Fold.Core p q₀ ⊆ S₀)
    (small : S₀ ⊆ Fold.Body p q₀)
    (dom : (Chamber.node x E b).chart.dom = ↑S₀)
    (dye : Paint x s)
    (keys : ∀ i : Fin N, ξ₀ i.val = Zone.physical K i.val)
local notation "rate₀" => (Ramp.cash δ K R h S L p q (law effect₁) n 1)
local notation "fee₀" => (Chamber.due δ K R h S L p q₀)

namespace Recorded
include v e₀ loc z
include listed small in
theorem affordable (r : 1 ≤ rate₀) : Cassette.small arg₀ rate₀ := by
  refine ⟨r,?_,?_,?_⟩
  · have k : M₀.1 ≤ Ridge.rows p q false :=
      (listed.card.trans_le (card_le_card small)).trans (loc.monotone (c:=false))
    exact (Nat.cast_le.mpr (k.trans (Nat.le_mul_of_pos_left _ z.scale.pos))).trans (cash_size z false)
  · change ((Bundle.count out.1.1.2.2 + 1:ℕ):ℝ) ≤ _
    rw [e₀.writes]
    have k : Bundle.count b.packet+1 ≤ Ridge.rows p q false :=
      (e₀.result.size e₀.localize).trans (loc.monotone (c:=false))
    exact (Nat.cast_le.mpr (k.trans (Nat.le_mul_of_pos_left _ z.scale.pos))).trans (cash_size z false)
  intro c
  exact (Nat.cast_le.mpr (v.arm_size c z.level)).trans (cash_size z c)

include time slot jump chain b₂ opened listed cut small dom dye keys
theorem push :
    Recorded p q K J l (n+1) s ξ₀ B' next₁ effect₁ state₀ ∧
      Preserve n T₀ next₁ D₀ effect₁ w.1.1 state₀.1.1 ∧
      Cassette.small arg₀ rate₀ ∧ fee₀ ≤ rate₀ := by
  have y := link jump e₀.toStage loc loc.2.1.symm time slot
  have c : Foam.Adds s ξ₀ (T₀ n).chart.dom D (B' n) := jump.before.dom.symm ▸ opened
  have h : C.chart.dom = ↑S₀ := by rw [jump.after];exact dom
  have g := Foam.occupied listed dye (fun _ => rfl) (z.injective keys) loc cut small h
  have eq : out.1.1 = (D.entry,V,C.list) := by
    rw [e₀.writes,jump.after]
    rfl
  have m := v.next (tag:=tag) y (fun p => jump.before.joined (chain p)) b₂ c g eq
  have b₁ : fee₀ ≤ rate₀ := by rw [time];exact cash_leaf z loc slot
  exact ⟨m.1,m.2,v.affordable z e₀ loc listed small (z.budget.trans b₁),b₁⟩

end Recorded
end NR15.Flag.Aux.Ramp
