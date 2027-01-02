import NR15.Sail.Extend

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sail

open NR53 NR53.Front NR53.Phys NR53.Repair NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR15.Ridge NR15.Mouth NR15.Descent NR15.Handoff Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b d h k l H N R t u : ℕ}
  {p : Scale} {S E C U V : Set (Fin n)} {i j m : Fin n}
  {a a₀ a₁ a₂ : Deck F n} {f : Mem Bool} {z z' : Cabinet F}
  {g g' : Fin n → Fin n} {χ : Fin n → Bool} {L L₁ L₂ : List (Stroke F n)}
  {Y : Type} {q : Fin n → Y} {G D : Matrix (Fin n) (Fin n) F}
  {X₀ K : Type} [Fintype X₀] [Fintype K] {B : Family F (Fin n) X₀} {A : Hubs B K}
  {P : K → FamilyOut F (Fin n)} {w : Look A z P} {e : Stroke F n}
  {π σ : Fin n → ℤ}
variable {δ μ : Fin n → ℕ} {φ : Set (Fin n) → ℕ}
variable {zs : List (Cabinet F)} {v : Grid F} {G₀ G₁ G₂ : Matrix (Fin n) (Fin n) F}
open NR15.Bank
variable {X : Type} {g₀ : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
  {pg : Bank.Page} {o : ℕ} {b₀ b₁ b₂ : Bank.New F n} {m₀ : Mem ℕ}
  {u₀ u₁ u₂ : Bank.Old F n} {v' : Grid F} {J : Matrix (Fin n) (Fin n) F}
  {M O : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {x : Meter.Source F n} {book : Mem Bank.Page} {k₁ k₂ t₁ t₂ d₁ d₂ j₀ j₁ j₂ j₃ : ℕ}
  {g₁ : Mem ℕ} {E₁ E₂ S₁ S₂ : Set (Fin n)}
variable {s : Chain.Strip} {strips : Mem Chain.Strip} {miss : List (Fin n) → ℕ}
  {fee : ℕ}
open NR15.Balance
variable {Z : List (Fin n)}

def depth (x : Meter.Source F n) (u : Bank.New F n) :=
  Meter.value (Meter.mark x.scale) (deck n u.state)

def PaidDepth (x : Meter.Source F n) (u₀ u₁ : Bank.Old F n) (b₀ b₁ : New F n) :=
  ∀ j, depth x b₁ j + x.load u₀ j ≤ depth x b₀ j + x.load u₁ j

theorem PaidDepth.join (a : PaidDepth x u₀ u₁ b₀ b₁)
    (b : PaidDepth x u₁ u₂ b₁ b₂) : PaidDepth x u₀ u₂ b₀ b₂ := by
  intro j
  have := a j
  have := b j
  omega

theorem PaidDepth.single (a : x.State u₁) (j : Release r u₁ u₀ pg o) (c : r.side = x.color)
    (h : x.scale.2.2 < mass x.scale (Bank.area r)) (p₀ : m ∈ Bank.area r)
    (u : Receipt g₀ r u₁ u₀ b₀ b₁ pg G m₀ L k)
    (d : x.load u₁ m = x.load u₀ m + pg.2.1) :
    PaidDepth x u₀ u₁ b₀ b₁ := by
  obtain ⟨_,_,_,_,_,_,_,w,rfl,_,_⟩ := u
  obtain ⟨_,v,_⟩ := w.motion
  have y : r.hours m = pg.2.1 := Nat.add_left_cancel ((a.cost j c h m).symm.trans d)
  intro i
  have l := series j.masked w.proven.follows w.proven.axis.trail x.scale i
  rw [(clock (p:=x.scale) v).1] at l
  have z := a.cost j c h i
  rw [congrFun (tempo j p₀) i,y] at z
  change Meter.value (Meter.mark x.scale) _ i ≤ depth x b₀ i + pg.2.1 * flag (Bank.area r) i at l
  rw [z,add_comm (x.load u₀ i),← Nat.add_assoc]
  exact Nat.add_le_add_right l _

theorem PaidDepth.process (q : Chain.Process g₀ book d k o u₁ u₀ S E t b₀ b₁ m₀ L G u)
    (e : g₀.color = x.color) (a : x.State u₁) (y : x.scale.2.2 < mass x.scale E)
    (h : m ∈ E) (v : x.load u₁ m = x.load u₀ m + t) :
    PaidDepth x u₀ u₁ b₀ b₁ := by
  induction q with
  | single r _ c _ w => exact PaidDepth.single a r (c.trans e) y h w v
  | pair _ _ sub q₁ q₂ ih₁ ih₂ =>
    have d₀ := q₁.path.support.trans sub
    have v₁ := q₁.path
    have v₂ := q₂.path
    rw [e] at v₁ v₂
    have m' := Mouth.monotone (p:=x.scale) d₀
    have h' := d₀ h
    have u := y.trans_le m'
    obtain ⟨k,b₂⟩ := across v₂ a u h'
    have b₁ := (across v₁ k y h).2
    exact PaidDepth.join (ih₁ k y h (by omega)) (ih₂ a u h' (by omega))

theorem PaidDepth.round (a : Ascent.Round x g₀ s u₁ u₀ i t b₀ b₁ L u)
    (e : g₀.color = x.color) :
    PaidDepth x u₀ u₁ b₀ b₁ := by
  obtain ⟨_,_,_,_,_,v,_,w⟩ := a.data
  obtain ⟨_,l,h⟩ := v.touches
  exact PaidDepth.process w e v.live (bottom v).1 l (v.depth l).1


theorem PaidDepth.fold (a : Ascent.Rise x g₀ strips d u₁ u₀ k t b₀ b₁ L u fee miss)
    (e : g₀.color = x.color) : PaidDepth x u₀ u₁ b₀ b₁ := by
  induction a with
  | nil => exact fun _ => le_rfl
  | cons _ q ih => exact PaidDepth.join ih (PaidDepth.round q e)


end NR15.Sail
