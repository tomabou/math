import NR15.Root.Rows

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

namespace M1
open DNS DNS.Spine NR15.Run
variable {v : Seed F} {e : I → ℕ} {χ : I → Bool} {a : Address}
  {n m : ℕ} {l : Stack}

open NR53.Front NR53.Skew.Hubs
variable {D : Mem F} {E : Fin a.1.1 ≃ I} {u : Fin a.1.1 → Fin a.1.1}

def deck (v : Seed F) := join (parcel v).1
def setup (j : Job F) : Layout F := (j,(parcel j.1).1.1.1,numbered (deck j.1))
def process (j : Job F) := answer (rows (setup j))

theorem deck_size (p : Spine.Stored K h e χ v) : (deck v).1 = Fintype.card I := by
  rw [deck,(join_all _ p.parts p.inj).2,DNS.names,card_image_of_injective _ p.inj,card_univ]

theorem processed (p : Spine.Stored K h e χ v) (s : Stars K h)
    (k : Graded K χ Bool.not) (w : ∃ i, MonoRow χ i f) (r : ∀ i, D (e i) = f i) :
    Reports K h e f (process (v,D)) := by
  have t := join_all _ p.parts p.inj
  obtain ⟨E,d⟩ := reindex t p.inj
  let u := fun i => E.symm (h (E i))
  have o : Align E h u := fun i => E.apply_symm_apply _
  have b := numbered_ok t
  have y (i : Fin (deck v).1) : i.val < (parcel v).1.1.1 ↔ χ (E i) = true := by
    rw [join_lt _ p.parts p.inj i.isLt (show (deck v).2 i.val = e (E i) from congrFun d i)]
    simp [dark]
  have l : (parcel v).1.1.1 ≤ (deck v).1 := by rw [deck,join,Stack.cat_len]; omega
  have x := report b (rows_ok p s k w r o b d l y)
  rw [d] at x
  exact o.report x

theorem max_order {Y : Report F} (p : Reports K h e f Y) : Y.1.1 ≤ Fintype.card I := by
  obtain ⟨L,T,x,y,z⟩ := p
  rw [y.1]
  exact (Reached.length x).trans (card_le_univ _)

def Process : Row (Job F) (Report F) := fun j y t =>
  let v := j.1
  let a := setup j
  1 ≤ t ∧ ((source v).1:ℝ) ≤ t ∧ ((parcel v).1.2.1:ℝ) ≤ t ∧
  (a.2.2.1.1:ℝ) ≤ t ∧ (a.2.1:ℝ) ≤ t ∧ (a.2.1:ℝ)*a.2.2.1.1 ≤ t ∧ Scan (rows a) y t

theorem process_cost (p : Spine.Stored K h e χ v) (s : Stars K h)
    (k : Graded K χ Bool.not) (w : ∃ i, MonoRow χ i f) (r : ∀ i, D (e i) = f i) :
    Process (v,D) (process (v,D)) (2*N I*R χ:ℕ) := by
  have a := max_order (processed p s k w r)
  let n := Fintype.card I
  let m := (dark χ univ).card
  have p₀ : (parcel v).1.1.1 = m := p.black
  have p₁ : (parcel v).1.2.1 ≤ n := p.length false
  have q : ((order (steer (rows (setup (v,D))).2)).1) ≤ n := a
  have y : ticks (steer (rows (setup (v,D))).2) + len (steer (rows (setup (v,D))).2) + 1 =
      n + n * m + n * m + n + 1 := by
    change (deck v).1 + (deck v).1 * (parcel v).1.1.1 + (deck v).1 * (parcel v).1.1.1 +
      (deck v).1 + 1 = _
    rw [deck_size p,p₀]
  change 1 ≤ _ ∧ _ ∧ _ ∧ ((deck v).1:ℝ) ≤ _ ∧ ((parcel v).1.1.1:ℝ) ≤ _ ∧
    ((parcel v).1.1.1:ℝ)*(deck v).1 ≤ _ ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩
  all_goals
    try change ((deck v).1:ℝ) ≤ _
    try change ((deck v).1+1:ℝ)*((parcel v).1.1.1+1:ℝ) ≤ _
    simp only [p.len,deck_size p,p₀,y,N,R]
    norm_cast
    dsimp [n,m] at *
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    try rw [Nat.mul_comm (dark χ univ).card]
    try rw [Nat.mul_assoc]
    omega

end M1
end NR15.Root.Flag
