import NR15.Ridge.Model

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ridge

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

theorem prior {B : Plate F n} (v : ∀ i ∈ L, TrueDepth (h i)) (t : B.Points h L)
    (l : Fin n) (g : l ∈ L) : TrueDepth (B.old l) := by
  have q := t.from_old l g
  exact ((v l g).below.pop (t.exists_at l g)).same
    ⟨q.len.symm,q.height.symm,fun m hm => (q.cells m (by rwa [q.height])).symm⟩

theorem size_step {B : Plate F n} (t : B.Points h L) (g : i ∈ L) :
    (h i).2.1 = (B.old i).2.1 + 1 := by
  rw [(t.from_old i g).height,Pile.pop,Nat.sub_add_cancel (t.exists_at i g)]

set_option maxHeartbeats 680000 in
theorem shelf (r : Shelf s p h j L P₀) (v : ∀ i ∈ L, TrueDepth (h i))
    (e : i ∈ L) (g : d ≤ (h i).2.1) :
    let k := head j (h i) i d
    k ∈ L ∧ d ≤ (h k).2.1 ∧ head j (h k) k d = k ∧
      (d < (h i).2.1 → d < (h k).2.1 ∧ (cell (h k) d).2.2.1 = 0) := by
  induction r generalizing d with
  | @flat p h j L P m _ b _ =>
    have u := (v i e).head.mp (b i e)
    have z : d = 0 := by omega
    subst d
    exact ⟨m,Nat.zero_le _,rfl,fun f => ((Nat.lt_irrefl 0) (f.trans_eq u)).elim⟩
  | @high p h j L P B a m _ _ _ _ t r _ _ _ ih =>
    cases d with
    | zero =>
      refine ⟨m,Nat.zero_le _,rfl,fun _ => ?_⟩
      exact ⟨t.exists_at j m,(t.coeff j m).trans r.pinned⟩
    | succ d =>
      have w := size_step t e
      have u := r.child i e
      have g₀ : d ≤ (B.old i).2.1 := by omega
      obtain ⟨b,y,o,c⟩ := ih _ u (fun l f => prior v t _ (r.subset _ u f)) rfl g₀
      have l := r.subset _ u b
      have k := size_step t l
      dsimp only
      rw [head_step (t.from_old i e) (t.head i e) g₀]
      refine ⟨l,by omega,?_,?_⟩
      · rw [head_step (t.from_old _ l) (t.head _ l) y]
        rw [show B.pin (head (B.pin i) (B.old i) i d) = B.pin i from b]
        exact o
      intro hh
      obtain ⟨a₁,a₂⟩ := c (by omega)
      refine ⟨by omega,?_⟩
      rw [cell_step (t.from_old _ l) a₁]
      exact a₂



end NR15.Ridge
