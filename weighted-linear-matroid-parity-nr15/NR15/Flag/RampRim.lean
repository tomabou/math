import NR15.Flag.RampRefill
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

variable {a₀ a₁ b₁ ξ ξ₁ : Mix.Shelf} {H P Q : Mix.Reg F N}
    {G : Grid F} {B₀ : Mix.Form F N}

variable {D₂ : ℕ → Stroke F N} {T₂ : ℕ → Station.Node F N}
    {T'' : Tape F} {u : ℕ}
    (z : Chamber.Means δ p K R h S L J l)

open Cassette
variable {B' : Mem (Mix.Reg F N)}

variable {w₁ : Cassette.Record F} {out : Hearth.Seal F} {tag : Cassette.History F}
    {ξ₀ : Mem ℕ} {M₀ : Ids} {d : Bool} {Ψ : ℕ → Dual F (Fin N → F)}
    {Z : TagTree.Array} {S₀ : Finset (Fin N)}

local notation "uid₀" => (fun i : Fin N => ξ₀ i.val)

variable {pick : Fold.Slot x → Fin N} {shelf : Rack.ListAt}
    {c : Bool} {e₁ : Fin N → F}
    {A₀ : Type} {view : A₀ → Bridge.Index × Bridge.Book F} {x₀ : A₀}


variable {t₀ : Fold.Slot x → ℕ} {clock₀ : ℕ}
    (age : Clock p t₀ clock₀) (dims : N ≤ K)
    (beat : Beat p q q₀ d n)
local notation "bin₀" => (address K p t₀)


variable {d' : Bool} {b' : Chamber.Cell F N m}
    {e' : Station.Stroke F N} {pick₀ : Fold.Slot x → Fin N}
    (linked : Ridge.Linked p q pick)

def placeIn (p : Level.Sound N x) (pick : Fold.Slot x → Fin N)
    (r : Fold.Slot x) (d : Bool) := if d then Fold.hub p r else pick r
def placeLevel (r : Fold.Slot x) (d : Bool) :=
  if d then Fold.bot r else Fold.bot r+1
def heightAt (r : Fold.Slot x) (d : Bool) :=
  if d then Fold.top r else Fold.bot r
def markAt (p : Level.Sound N x) (K : ℕ) (t : Fold.Slot x → ℕ)
    (r : Fold.Slot x) (d : Bool) := Zone.mark K (address K p t r) + d.toNat
def earlierMark (p : Level.Sound N x) (K : ℕ) (t : Fold.Slot x → ℕ)
    (r : Fold.Slot x) (d : Bool) :=
  if d then Zone.mark K (address K p t r) else previous K p t r

structure Rim (p : Level.Sound N x) (K : ℕ) (t : Fold.Slot x → ℕ)
    (r : Fold.Slot x) (d : Bool) (b : Chamber.Cell F N m) (D : Station.Stroke F N) : Prop where
  axis : b.pivot = Fold.hub p r
  level : b.level = heightAt r d
  pivot : D.pivot = Fold.hub p r
  mark : Station.named D = markAt p K t r d
  cap : b.limit ≤ Zone.endAt K (address K p t r)

variable (w : Rim p K t₀ q₀ d b D)
namespace Rim

theorem last_lev (p : Level.Sound N x) (r : Fold.Slot x) : heightAt r (late r) = Fold.top r := by
  simp only [heightAt,late,decide_eq_true_eq]
  split
  · rfl
  exact le_antisymm (not_lt.mp (by assumption)) (Fold.depth p r)

theorem last_mark (p : Level.Sound N x) (K) (t : Fold.Slot x → ℕ) (r) :
    markAt p K t r (late r) = finalPin K p t r := by
  unfold markAt finalPin late Ridge.width
  split <;> rename_i h <;> simp [h]

include w
theorem area :
    (Chamber.node x E b).chart.dom = ↑(Ridge.finalArea p q₀ d) := by
  change Level.cell x b.level b.pivot = _
  rw [w.level,w.axis]
  cases d
  · ext;exact Fold.in_core.symm
  ext;exact Fold.in_body.symm

include beat linked
theorem landed :
    (Chamber.node x E b).chart.dom = ↑(Ridge.region p q pick (n+1)) := by
  rw [beat.finalArea linked,w.area]

theorem stage (r : Beat p q q₁ d' (n+1)) :
    b.pivot = placeIn p pick q₁ d' ∧ b.level = placeLevel q₁ d' ∧
      D.pivot = placeIn p pick q₁ d' ∧ Station.named D = earlierMark p K t₀ q₁ d' := by
  rw [w.axis,w.level,w.pivot,w.mark]
  rcases r.locate_prev (Nat.succ_pos _) with ⟨y,l⟩|⟨y,u,g,t⟩
  · have e := beat.unique l
    rw [e.1,e.2,y]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have e := beat.unique t
  rw [e.1,e.2,y,last_lev (p:=p),g.1.1,last_mark]
  exact ⟨(linked _ _ r.sub g).symm,rfl,(linked _ _ r.sub g).symm,
    (g.previous (N:=K) (t:=t₀)).symm⟩

end Rim
end NR15.Flag.Aux.Ramp
