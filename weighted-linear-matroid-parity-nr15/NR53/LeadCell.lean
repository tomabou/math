import NR53.RestitchForest

/-! An actual parent reuses a broad preceding child, or changes side. All relevant conditions are stated on the cells read by the postorder scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Recover Phys.Reader
open scoped Classical
variable {a : Fin n → Fin p → Prop} {root f g : Fin n → Fin n} {k : Fin n}
  {π q s t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F} {X : Set (Fin n)}
  {α β : Spin.Structure (Fin n)} {P₀ P₁ : FamilyOut F (Fin n)}
  {A : Form F (Fin n → F)}
  {B B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : Tagged F (Fin n) (Fin p)} {Q R : Fin n → Tagged F (Fin n) (Fin p)} {b : Bool}
open Spin

section

def FollowsAt (x : Refill.File F) (n o : ℕ) :=
  ∀ (j k : Fin n), (x.flags o).1 = j.val → ∀ X : Set (Fin n),
    k ∈ X → IndexStack.wide k X → (∀ i ∈ X, Selected x n o i) →
    (∀ i ∈ X, (x.cell i.val o).1 = k.val) →
    (∀ i, Selected x n o i → rowBits n x.rows i = true → i ∈ X) →
    Bands.linked (rowBits n x.rows) k j

open Skew.Hubs Wedge.Replay
namespace Station
variable (e : Station x a tip root o α q P₀ f Q) (d : Setup x p tip root)
local notation "J" => active α root f
local notation "U" => e.hubs d j v A
local notation "M" => small n x.rows
local notation "σ" => tones n x.rows
local notation "V" => family α root f q j v A
local notation "N" => (fun k : Heads α root f => Q k.val)
include e d

theorem follows_at (ord : Ordered U J j M)
    (w : (Refill.tag x n).Known o α.zone π q s l j v B) : FollowsAt x n o := by
  intro j' k pin X held wide sub cell row
  have z : j' = j := Fin.ext (pin.symm.trans w.pin)
  subst j'
  have y (i) (m : i ∈ X) : i ∈ α.zone := (w.area _).mp (sub _ m)
  have v (i) (m : i ∈ X) : f i = k :=
    Fin.ext ((e.live (y _ m)).head.symm.trans (cell _ m))
  have u : k ∈ centers f α.zone := (v _ held) ▸ e.split.inside _ (y _ held)
  have t : X ⊆ Reader.part f k := fun _ h => v _ h
  exact e.follows d ord u (Bands.lift_wide wide held t k)
    (fun i l a => t (row i ((w.area _).mpr l) a))

end Station

end

/-! The exchange priority invariant implies the required branching rule at a live node. -/
set_option maxHeartbeats 1600000 in
theorem Station.rule {h : v j = 1} (e : Station x a tip root o α q P₀ f Q)
    (d : Setup x p tip root) (child : Built b α π q s P₀ B)
    (pos : 0 < l) (held : j ∈ α.zone) (allow : Allowed q s j v)
    (legal : Wedge.Legal q s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (sm : ∀ i ∉ α.zone, v i = 0)
    (range : b = true → ∀ i, v i ≠ 0 → q i - q j < 2*l)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch q j m) s (installed P₀ q A j v) (stars F j α.zone))
    (entry : (Refill.tag x n).Known o α.zone π q s l j v (B.trans (liftAt A j v h)))
    (c : ∀ i ∈ α.zone, s i = tones n x.rows i) :
    FollowsAt x n o := by
  have b := Built.raise (h:=h) child pos held allow legal off sm range all
  have r := correct_side legal off c
  have y := lights held allow sm c
  have ord := e.ordered d pos held h y r off cross sm entry (with_tones c b.good.located (all _ pos))
  exact e.follows_at d ord entry

/-! The rule holds at each valid row of the physical reconstruction scan, in the presence of intervening disjoint subtrees. -/
set_option maxHeartbeats 1300000 in
theorem all_rules (c₀ : Setup x p tip root) (w : Orders x b o α π q s P₀ B)
    (t : α.Pairs (leafTag a root tip))
    (base : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ α.zone, s i = tones n x.rows i)
    (clean : (Refill.tag x n).Fresh o α.zone) :
    ∀ j, o ≤ j → j < o+α.nodes → FollowsAt x n j := by
  induction w with
  | void | pair =>
    intro j e d
    simp [Structure.nodes] at d
    omega
  | @merge o α β _ _ _ _ _ _ _ c d w h k =>
    rw [Structure.nodes,← Nat.add_assoc]
    intro j lo hi
    by_cases z : j < o+α.nodes
    · exact h t.1 (fun _ y => base _ (.inl y)) (fun _ y => paint _ (.inl y))
        (clean.sub Set.subset_union_left) _ lo z
    exact k t.2 (fun _ y => base _ (.inr y)) (fun _ y => paint _ (.inr y))
      (clean.next w c.kept.taped.span) _ (le_of_not_gt z) hi
  | raise c pos held allow legal off cross sm range all entry data ih =>
    rw [Structure.nodes,← Nat.add_assoc]
    intro j lo hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with r|rfl
    · exact ih t base paint clean _ lo r
    obtain ⟨f,G,v⟩ := place c₀ c t base paint clean
    exact v.rule c₀ c.kept.taped.built pos held allow legal off cross sm range all entry paint
  | adjust _ _ y v =>
    exact v t (fun _ q => (y _ q).1.trans (base _ q))
      (fun _ q => (y _ q).2.2.trans (paint _ q)) clean

end NR53.Branched.Restitch
