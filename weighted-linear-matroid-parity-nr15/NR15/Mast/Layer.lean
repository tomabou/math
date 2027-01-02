import NR15.Mast.Plain
import NR53.RibbonWalk
import NR53.LevelExtent
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mast

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset
open NR53.Phys NR53.Front NR53.Phys.Bands NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched.Rescan.Period
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n r t : ℕ}
  {p s π : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {a : Fin n → Fin n} {x : Cabinet F}
  {z : Roll.Layer F} {T : Fin n → FamilyOut F (Fin n)} {b₀ : Replace.Packet F} {e : ℕ}

structure At (x : Cabinet F) (r : ℕ) (h : Fin n → Pile F) (L : Set (Fin n)) (j : Fin n) : Prop where
  site : L = Level.cell x r j
  pile : ∀ i ∈ L, Pile.Same (h i) (Level.past x r i)

namespace At

variable (q : At x r h L j)
include q

theorem bound (u : d.Points h L) (i : Fin n) (y : i ∈ L) :
    r < Level.depth x i.val := by
  have f := (u.exists_at i y).trans_eq (q.pile i y).height
  rw [Level.past_depth] at f
  omega

theorem step (u : d.Points h L) (i : Fin n) (y : i ∈ L) :
    Level.label x i.val (r+1) = (d.pin i).val := by
  rw [← Level.next_label,← (q.pile i y).last (u.exists_at i y)]
  exact u.head i y

theorem next (c : Level.Sound n x) (u : d.Points h L)
    (m : d.Inside s j L P) (t : k ∈ centers d.pin L) :
    At x (r+1) d.old (part d.pin k) k := by
  have h₁ : k ∈ Level.cell x r j := q.site ▸ t.1
  have h₂ : k ∈ Level.cell x (r+1) k :=
    ⟨q.bound u _ t.1,(q.step u _ t.1).trans (congrArg Fin.val t.2)⟩
  have sub := branch_eq u m t
  constructor
  · rw [(Level.layers c.own c.order r).part h₁ h₂,Level.children,← q.site,← sub]
    ext i
    change (i ∈ L ∧ (Pile.top (h i)).2.1 = k.val) ↔ i ∈ L ∧ _
    exact and_congr_right fun v => by rw [q.step u _ v,u.head _ v]
  intro i y
  rw [← sub] at y
  rw [Level.past_lower]
  exact (u.from_old _ y.1).trans ((q.pile _ y.1).prev (u.exists_at _ y.1))

theorem wide (a : Bound.Broad n x) (u : d.Points h L) (m : j ∈ L) : ¬Tiny L := by
  rw [q.site]
  exact a r j (q.site ▸ m) (q.bound u _ m)

end At


end NR15.Mast
