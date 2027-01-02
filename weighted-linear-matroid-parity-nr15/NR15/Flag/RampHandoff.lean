import NR15.Flag.RampBridge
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

namespace Bridge
variable {A₀ : Type} {a₁' : Rack.ListAt} {c : Bool}
    {ι : Type} {w : ι → ℝ} {d : ℝ}

variable {B' : Mem (Mix.Reg F N)}
    (v : Stored p q K J l (o+t) s uid T₀ D₀ T a₀ b₀)
    (height : 6*(Ridge.finish p q + 1) ≤ S*h)
    (ext : ∀ i, uid i ∉ Zone.arms K (Ridge.rank p q))
    (inc : Moor.incoming s uid T₀ D₀ o (o+t) ≤ Rack.scope B' o t)
    (bounds : Rack.BatchBound p q a₁' (o+t) n)
    (records : ∀ i < n, Mix.Records (Rack.atIds a₁' (o+t+i)) (B' (o+t+i)))
    (distinct : Mix.consistent (Rack.scope B' (o+t) n))
    (fresh : ∀ c j y, Rack.scope B' (o+t) n c j y →
      (∀ i ∈ (T₀ (o+t)).chart.dom, uid i ≠ j) ∧ j ∉ Zone.arms K (Ridge.rank p q))
    (ok : o+(t+n) ≤ Ridge.finish p q)

local notation "go₀" => (((o,t+n,G),(a₁',S*h,l),(T,a₀,b₀)) : Request F)
local notation "next₀" => (Rack.unionAt (a₁',o+t,n))
local notation "room₀" => (Rack.scope B' o (t+n))
local notation "probes₀" => (Rack.scope B' (o+t) n)
local notation "toll₀" => (Ramp.toll δ K R h S L p q (law D₀) o t n)
local notation "price₀" => (area K R p q o (t+n))
local notation "left₀" => (Debt.value (law D₀) price₀ (K*h) o t)

include z bounds ok
theorem probes (c : Bool) :
    Mix.tally (Rack.batch (a₁',o+t,n) c) ≤ S*Ridge.rows p q c := by
  have r : 108 ≤ S := by have := z.work;have := z.level;omega
  have e := Nat.mul_le_mul_left 6 (band_le (p:=p) (q:=q) (o:=o+t) (t:=n)
    (by rwa [Nat.add_assoc]) c)
  rw [← Nat.mul_assoc] at e
  exact (bounds.price c).trans (e.trans (Nat.mul_le_mul_right _ r))

theorem internal :
    Cloth.Model K R S price₀ (Ridge.rows p q) next₀ := by
  refine area_price ok z (Rack.orderly _) ?_
  intro c
  exact (bounds.size c).trans (Nat.mul_le_mul_left _ (by rw [band_add];omega))

include v height ext inc records distinct fresh
theorem handoff (mid : (t+n)/2 = t)
    (start : Moor.Active B₀ room₀ (Moor.current s uid T₀ o) G) :
    ∃ G', Draft δ go₀ G' toll₀ ∧
      Moor.Active B₀ probes₀ (Moor.current s uid T₀ (o+t)) G' := by
  have y := internal z bounds ok
  have b : Mix.Indexed next₀ probes₀ := (Rack.records records).indexed distinct
  rw [Rack.scope_add] at start
  have g := v.pass (β:=left₀) z height ext inc le_rfl y rfl b (v.avoids ext fresh) start
  have f : right go₀ = (a₁',o+t,n) := by simp only [right,mid,Nat.add_sub_cancel_left]
  have e : left go₀ = query T a₀ o t (S*h) false l := by simp [left,mid]
  refine ⟨_,⟨toll_one z,?_,?_,?_,?_,?_⟩,g.2⟩
  · intro c
    rw [f]
    exact (Nat.cast_le.mpr (probes z bounds ok c)).trans (toll_ge z c)
  · intro c
    exact (Nat.cast_le.mpr ((v.width c).trans
      (Nat.le_mul_of_pos_left _ z.scale.pos))).trans (toll_ge z c)
  · intro c
    exact (Nat.cast_le.mpr (v.size c z.level)).trans (toll_ge z c)
  · rw [job,e,f]
    exact g.1
  rw [job,e,f]
end Bridge
end NR15.Flag.Aux.Ramp
