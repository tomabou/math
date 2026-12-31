import NR53.TieLabMidObserveAll
import NR53.TieLabGaugeTrim
import NR53.TieLabTagRoots
import NR53.TieLabPeel

/-! The actual extraction supplies the physical map, raw pairing and complete order data of the ordinary subset. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical

section
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {R T : ℕ}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}
variable {r : Layer F n} {h' : Fin n → Pile F} {w : Fin n → Bool}
  {D₀ : Plate F n} {P₁ : FamilyOut F (Fin n)} {m : ℕ}
variable {a k₀ : ℕ} {v v' : Grid F} {e : Segment} {y₀ y₁ : Atlas F}
  {z₀ : Cabinet F} {ξ ξ' : ℕ → Fin n → F}
  {book book' : Mem Segment}
variable {S : Outline F n} {f₀ : Fin n → ℕ}
open Phys.Bands Branched.Rescan
variable {δ δ' : Fin n → ℕ} {x₀ x₁ : Pencil F}
open Phys.Reader Wedge.Spin

structure Reported (z : Cabinet F) (L : Set (Fin n)) (root : Fin n → Fin n)
    (K : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (α : Spin.Structure (Fin n)) (P₀ : FamilyOut F (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) : Prop where
  size : (Collect.extract (Roll.layer z)).1 = α.nodes
  area : α.zone = L
  pairs : respects root α
  sub : ∀ i j, α.together i j → currentPin n z i = currentPin n z j
  same : ∀ i ∈ L, ∀ j ∈ L, currentPin n z i = currentPin n z j → α.together i j
  kept : Kept (Branched.orderTag n (Collect.extract (Roll.layer z))).Known false 0 α
    (leafPrice n z) (evalAt n z.1.1.1.2) (Branched.signs (shade n z)) P₀ A₀
  dual : mat A₀ = M
  raw : Forest.RawAt α A₀ (Uncut.change K M)
  full : ∃ H, physical (forestForm H A₀) = Uncut.change K M ∧ Blank α H

theorem generate [NeZero n] (l : (Repair.printed z).1.1 = n) (e : Proper n z)
    (v : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate L (currentPin n z) (piles n z)) :
    ∃ α P A₀, Reported z L (Recording.label τ) K M α P A₀ := by
  obtain ⟨P,m⟩ := v.shelfFamily
  have w := outside_alt (currentPin n z) v.alt
  obtain ⟨α,Q,A₀,k,a,b,c,d,f,j,g,y⟩ := Collect.ByOwner.sample_full (T:=P)
    (Reader.binary τ) v.view w (fun _ _ u => ite_eq_left u) v.valid t.closed t.flat
    (Retie.sign_odd _) (shown l e) (fun _ x => m _ x.2)
  exact ⟨α,Q,A₀,k,a,b,c,d,f,j,y,matrixForm w,g,
    fun i j u => by rw [matrix_at];exact ite_eq_left (c _ _ u)⟩

end

/-! The boundary forest stores all physical entries, while exterior prices are allowed to be pending. -/
section
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Ordinary Phase NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F} {b : Bool}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)

def readColors (n : ℕ) (x : Tableau F) (i : Fin n) := x.1.2.1 i.val

def leafValues (n : ℕ) (x : Tableau F) (i : Fin n) := x.2 i.val

structure Imported (τ : Reprice.Task (Ordinary.Name p S) n) (α : Spin.Structure (Fin n)) (P : Fin n → ℤ)
    (heads : Mem ℕ) (x : Tableau F) (κ : Replace.Packet F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  sites : Branched.Aligned (Branched.layout τ) α
  pairs : respects (Recording.label τ) α
  other : ∀ i ∉ α.zone, P i = leafValues n x i
  size : κ.1 = α.nodes
  tags : Tags α heads
  saved : ∃ Y A₀ H, Kept (orderTag n κ).Known false 0 α
    (leafValues n x) P (shades n x) Y A₀ ∧ mat A₀ = M ∧
    Blank α H ∧ physical (forestForm H A₀) = readable n x

theorem compatible_layout [NeZero n] (v : respects (Recording.label τ) α)
    (l : α.zone = Set.range (Branched.layout τ).leg) : Branched.Aligned (Branched.layout τ) α := by
  refine ⟨l,fun V => v.closed (fun i j h => ?_)⟩
  simp only [from_leg,(Gauge.names τ i j).mp h]

theorem tags_of (v : Separate (Set.range a.leg) (currentPin n z) (piles n z))
    (e : Proper n z)
    (u : Reported z (Set.range a.leg) g K M α Y A₀) :
    Tags α (Repair.printed z).2.1 := by
  intro i h j
  rw [u.area] at h
  rw [e i,e j,Fin.val_inj]
  refine ⟨u.sub i j,fun t => u.same i h j ?_ t⟩
  rwa [v.closed j,← t,← v.closed i]

end

end NR53.Repair.Actual.Middle
