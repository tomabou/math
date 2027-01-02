import NR53.InitLabPeriodCurrent
import NR53.IndexHop

/-! The actual index stack points to the ID witness at the cut depth. Each step uses the stored child pointer and the old in-scope price. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}
open Matrix Skew Skew.Hubs Wedge Wedge.Recover Packing
open scoped Classical
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {s : Fin n → ℤ} {l : IndexStack F} {H p : ℕ}
  {α : Fin n → Fin p → Prop} {f : Fin n → Prop}
  {A : Tagged F (Fin n) (Fin p)} {v : Inventory F (Fin p) n}

def Labelled (x : Cabinet F) (s : Fin n → ℤ) (α : Fin n → Fin p → Prop)
    (v : Inventory F (Fin p) n) (d : ℕ) (j : Fin n) (A : Tagged F (Fin n) (Fin p)) :=
  Badge α v s (outside x d) (past x d) j (cell x d j) A

theorem level_zero (q : Verified x C root s) (j : Fin n) :
    cell x 0 j = {i | currentPin n x i = j} := by
  ext i
  simp [cell,Level.label,q.names i,Fin.val_inj]

theorem Verified.read_badge (q : Verified x C root s) (g : i ∈ cell x d j)
    (positive : d < Level.depth x i.val) (color : Front.paint n x.1.1 = s) (flex : Flexible s v)
    (saved : Readable α v x f) (dead : ∀ i : Fin n, f i → Level.depth x i.val = 0) :
    ∃ A, Labelled x s α v d j A := by
  induction d generalizing j with
  | zero =>
    obtain ⟨_,_,y,_⟩ := q.branch g
    have w := y.held
    have t : 0 < Level.depth x j.val :=
      (Level.step ((q.layer _).tree j ⟨_,g⟩) g positive).1 j w
    rw [level_zero q j] at w
    obtain ⟨A,z⟩ := saved j w (fun b => t.ne' (dead _ b))
    rw [color] at z
    refine ⟨A,?_⟩
    unfold Labelled
    rw [level_zero q j]
    exact z.move flex q.odd (fun _ _ => by simp [outside,priceAt,evalAt])
      (fun _ _ => Pile.Same.refl _)
  | succ d ih =>
    obtain ⟨k,w⟩ := (q.layer d).covers i (Nat.le_of_succ_le g.1)
    obtain ⟨A,z⟩ := ih w (by omega)
    unfold Labelled at z
    cases z with
    | leaf _ _ e =>
      have u := length_pos (q.heights i) (show d < Level.depth x i.val from g.1)
      rw [length_past x i,e i w] at u
      omega
    | @high _ _ _ _ _ B t G _ _ _ z₀ y pts m lower =>
      obtain ⟨ck,lk⟩ := child_cell (q.layer d) w g pts m
      refine ⟨G j,?_⟩
      unfold Labelled
      rw [lk]
      apply (lower j ck).move flex q.odd
      · intro i b
        have h := m.subset j ck b
        exact (inside_price h _ (z₀ i h) (y i h)).symm
      intro i b
      rw [past_lower]
      exact pts.from_old i (m.subset _ ck b)

end NR53.Branched.Rescan.Period
