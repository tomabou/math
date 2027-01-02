import NR15.Wake.Round
import NR15.Wake.Noting
import NR15.Ascent.Travel
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ascent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {A : Mem Chain.Strip} {B : Mem Chain.Strip}

open NR53.Wedge NR15.Bank NR15.Ridge NR15.Descent NR15.Handoff
variable {X : Type} {g : Actual.Middle.Target F X n}
  {b₀ b₁ b₂ : Bank.New F n} {s : Chain.Strip} {m₀ m₁ m₂ : Mem ℕ}
  {G G₁ G₂ : Matrix (Fin n) (Fin n) F} {L L₁ L₂ L₃ : List (Stroke F n)}
  {o h J Q w u l₀ w₀ z₀ z₁ j₁ j₂ t₁ t₂ : ℕ} {δ c₀ c₁ c₂ : ℝ}
  {κ : Spin.Archive F (Fin n)} {Z : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
  {D D₀ D₁ D₂ : Chain.Desk F} {χ : Fin n → Bool}
variable {z z' : List (Fin n) → ℕ}
variable {E₀ E₁ E₂ : Chain.Desk F}


theorem one_step (v : Flake.Entry δ (A j₀,D₀) (D₁,m₀) c₀) :
    Flake.update δ ((A,j₀+1),D₀) ((A,j₀),D₁) c₀ ∧
    Flake.noting δ (((A,j₀+1),D₀),n,m₁) (((A,j₀),D₁),n,Journal.meet n m₁ m₀)
      (c₀+n) := by
  refine ⟨⟨decide_eq_true (Nat.succ_pos _),rfl,?_⟩,
    decide_eq_true (Nat.succ_pos _),rfl,rfl,_,_,v,rfl,rfl⟩
  obtain ⟨_,_,_,_,w,_⟩ := v
  exact ⟨_,_,_,_,w⟩

theorem count_cost (q v : ℝ) (k n : ℕ) :
    q + (k:ℝ)*n + (v+n) = q + v + ((k+1:ℕ):ℝ)*n := by
  push_cast
  ring

theorem Rise.both (v : Rise x g A d a a₀ k t b₀ b₁ L u w z)
    (y : 0 ≤ δ) (f : Ascent.Shape x g N h J)
    (e : Volume.End κ (deck n b₁.state) c L₃ g.color (leafPrice n b₁.state) σ)
    (Z : List (Fin n)) (r : Chain.Filled g.rows x.cap a₀ b₀ D₀)
    (t₀ : Flake.Same D₀ E₀) :
    let pay := rate δ x.scale x.cap N h J κ Z b₀ b₁ c σ L L₃ k t u w z
    ∃ D₁ E₁ key, Chain.Filled g.rows x.cap a b₁ D₁ ∧ Flake.Same D₁ E₁ ∧
      Journal.Stores (deck n b₁.state) L key ∧
      Walk (Flake.update δ) ((A,d+k),E₀) ((A,d),E₁) pay k ∧
      Walk (Flake.noting δ) (((A,d+k),E₀),n,Journal.levels n b₀.state)
        (((A,d),E₁),n,key) (pay+k*n) k := by
  induction v generalizing L₃ with
  | nil =>
    refine ⟨_,_,_,r,t₀,Journal.Stored_start _ _,?_⟩
    simp only [rate,ledger_nil,amount_zero,Nat.cast_zero,zero_mul,add_zero]
    exact ⟨.nil _,.nil _⟩
  | @cons d k t b j u w a a₁ a₀ i b₀ b₁ b₂ L₁ L₂ z v q ih =>
    obtain ⟨D₁,E₁,s,m₁,g₁,v₁,l₀,l⟩ := ih (Rise.prior q e) r
    obtain ⟨D₂,E₂,r₂,m₂,g₂,v₂,h₂⟩ := q.tagged y f e Z m₁ g₁
    obtain ⟨j₀,j₁⟩ := one_step (n:=n) (m₁:=s) h₂
    have c₁ := v.history q.course.trail.left
    have c₂ := q.course.trail
    have p := l₀.trans (Walk.one j₀)
    have b := l.trans (Walk.one j₁)
    rw [count_cost] at b
    unfold rate at p b
    rw [sum_amount,ledger_add x.scale h c₁ c₂ e.course.trail] at p b
    rw [show d+(k+1) = d+1+k by omega]
    exact ⟨_,_,_,m₂,g₂,Journal.Stores.merge c₁ c₂ v₁ v₂,p,b⟩

end NR15.Ascent
