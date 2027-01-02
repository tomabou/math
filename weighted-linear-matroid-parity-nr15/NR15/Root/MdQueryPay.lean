import NR15.Root.MdQueryMatrix
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Court
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred.Ledger
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Postorder
open Matrix Finset NR15.Compact NR15.Root.Slice NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b a M t u k q r : ℕ} {L : Set (Fin n)}
  {K : Matrix (Fin (span n)) (Fin (span n)) F}
  {G : Matrix (Fin n) (Fin n) F} {i j : Fin n} {x y : Fin (span n)}
  {V : Grid F} {m B R b₀ : Mem Bool}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "dark" => Bands.colors n b₀
local notation "lit" => Bands.colors (span n) B
local notation "orig" => original n


open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Circuit NR53.Wedge.Spin.Crop
open NR53.Skew NR53.Repair.Actual.Forest NR53.Repair.Actual.Retie
variable {X : Set (Fin n)} {Z Y : Matrix (Fin n) (Fin n) F}
  {A : Form F (Fin n → F)}
  {P : (Fin n → F) →ₗ[F] (Fin n → F)}
  {R₁ : Form F (Fin (span n) → F)}
  {U : Circuit.Part F (Fin (span n))}
  {O : Set (Fin (span n))}
  {I : Type} [Fintype I] {β : Base I n} {D₀ : I → Act F n} {ls : List I}
  {E : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
local notation "emb" => (Function.Embedding.refl (Fin n))

open NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched
open NR15.Root.Carve

variable [NeZero n]
attribute [local instance] nonempty_world
variable [DecidableEq I] {θ : Fin n → Fin n} {π : Fin n → ℤ} {Γ : I → Upper (Fin n)}
  {Q₀ : I → FamilyOut F (Fin n)} {s σ : Fin n → Bool} {a₀ : Desk F} {board : Flip.Board F}
  {W : Matrix (Fin n) (Fin n) F}
local notation "pre" => beforeEntry β D₀ ls (Function.Embedding.refl (Fin n))
local notation "back" => fun H => contactForm (Base.sockets β) β E D₀ ls (Pad (Function.Embedding.refl (Fin n)) H)

open NR15.Filtered NR15.Reel
local notation "L₀" => (⋃ g, Base.area β g)
local notation "F₀" => frontBoard a₀
local notation "χ₀" => inputColor (Desk.screen a₀) β D₀
local notation "U₀" => (Filtered.chain (Reel.step n κ)
  (Tidy.unmarked n κ μ b₀ N H a) (Prod.fst κ))⁻¹
local notation "K₀" => Spin.physical ((back) A)
local notation "m₀" => Tidy.unmarked n κ μ b₀ N H a
local notation "T₀" => Filtered.chain (Reel.step n κ) (fun _ => True) (Prod.fst κ)
variable {V₁ : Grid F}

variable {T : Form F (Fin n → F)} {F₁ : Form F (Fin (span n) → F)} {Y₀ : List (Fin n)}
  {M₁ : Matrix (Fin (span n)) (Fin (span n)) F}
  {τ h : Fin n → ℤ} {R₀ : Flip.Board F}
open NR53.Elim
local notation "mov" => wholeList (Function.Embedding.refl (Fin n)) β ls Y₀


open NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Front.Pile NR53.Phys.Reader.Collect.Balance
open NR15.Root.Thin
variable {M₂ : Mem Bool} {κ' : Replace.Packet F} {D' : Split.Table}
    {p₁ : Mem ℕ} {b₁ : Mem Bool} {σ' : Fin n → Bool} {L₁ : Links}
    {V₂ : Grid F} {T₁ : ℕ} {J : Ids} {x₁ : ℕ}
local notation "U₁" => (Filtered.chain (Reel.step n κ')
  (Tidy.unmarked n κ' μ b₁ N H a) (Prod.fst κ'))⁻¹
local notation "pick₁" => Tidy.unmarked n κ' μ b₁ N H a
local notation "W₁" => broad ((U₀)*(U₁))
local notation "J₀" => enumerate M₂ (span n)

variable {n₀ N₀ H₀ k₀ M₀ M₁ : ι → ℕ}
  {l₀ l₁ m₁ : ι → Mem Bool} {A₀ A₁ : ι → Replace.Packet F}
  {f f₁ : ι → Split.Table} {p p' : ι → Mem ℕ}

abbrev CallRows (F : Type) := (Ids × ℕ) × Flip.Board F × Grid F

theorem coverPaid (a : ι → CallRows F) (h : Budget S)
    (t : ∀ i, Match.Room (span (a i).1.2) (a i).1.1.1 (S i)) :
    Paid F a (fun i => Flip.writeRows (a i).1.1.2
      (closure (a i).1.2 (a i).1.1 (a i).2.1 (a i).2.2) (a i).1.1.1) S := by
  let x := Fixed.var (F:=F) (X:=(CallRows F × ℕ) × ℕ)
  have w := Flip.fixed_cell x.fst.fst.snd.fst (x.fst.fst.fst.fst.snd.get x.fst.snd) x.snd
  have f₀ := Fixed.by_test (x.snd.lt x.fst.fst.fst.snd)
    ((x.fst.fst.snd.snd.get x.snd).get x.fst.snd) w
  have j : Fixed F (fun x : CallRows F => span x.1.2) := by circuit
  have b := Fixed.var (F:=F) (X:=CallRows F)
  have y := b.fst.fst.fst.payRect j f₀ a h (fun i => ⟨(t i).2.1,(t i).1,(t i).2.2⟩)
  exact (Paid.input.fst.fst.pair y).seq (Flip.paid_write _ h (fun i => (t i).2.1))

theorem paid_complete (δ : ℝ)
    (B : ι → Flip.Board F) (E : ι → Mem Bool)
    (z : Budget S)
    (ct : ∀ i, Match.Room (span (n₀ i)) (enumerate (E i) (span (n₀ i))).1 (S i))
    (v : ∀ i, Thin.Ready (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i)
      (enumerate (E i) (span (n₀ i))).1 (A₀ i) (f i) (p i) (l₀ i) (m₁ i))
    (u : ∀ i, Thin.Ready (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₁ i)
      (enumerate (E i) (span (n₀ i))).1 (A₁ i) (f₁ i) (p' i) (l₁ i) (m₁ i))
    (w : ∀ i, Thin.Ready.Price δ (N₀ i) (H₀ i) (k₀ i) (M₀ i)
      (enumerate (E i) (span (n₀ i))).1 ≤ S i)
    (w' : ∀ i, Thin.Ready.Price δ (N₀ i) (H₀ i) (k₀ i) (M₁ i)
      (enumerate (E i) (span (n₀ i))).1 ≤ S i) :
    Paid F (fun i => ((onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i)
        (A₀ i) (f i) (p i) (l₀ i) (fun _ _ => 0)).1,
        (onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₁ i)
        (A₁ i) (f₁ i) (p' i) (l₁ i) (fun _ _ => 0)).1,
      m₁ i,E i,B i))
      (fun i => completeRows (n₀ i) (N₀ i) (H₀ i) (k₀ i) (A₀ i) (A₁ i)
        (f i) (f₁ i) (p i) (p' i) (l₀ i) (l₁ i) (m₁ i) (E i) (B i)) S := by
  let a := fun i => ((onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i)
        (A₀ i) (f i) (p i) (l₀ i) (fun _ _ => 0)).1,
        (onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₁ i)
        (A₁ i) (f₁ i) (p' i) (l₁ i) (fun _ _ => 0)).1,
      m₁ i,E i,B i)
  let J := fun i => enumerate (E i) (span (n₀ i))
  let X := fun i => window (n₀ i) (J i) (B i)
  have y := Paid.input (F:=F) (a:=a) (T:=S)
  have r := y.fst.fst.fst
  have q := y.snd.snd
  have sz := r.seq ((show Fixed F (fun n : ℕ => span n) from by circuit).paid _ z)
  have d := (sz.pair q.snd.fst).seq
    (Fixed.left.enumerate (show Fixed F (fun y : (ℕ × Mem Bool) × ℕ => y.1.2 y.2)
      from by circuit) _ z (fun i => (ct i).1))
  let x := Fixed.var (F:=F) (X:=(((ℕ × Flip.Board F) × Ids) × ℕ) × ℕ)
  have g := Flip.fixed_cell x.fst.fst.fst.snd (x.fst.fst.snd.snd.get x.snd) x.fst.snd
  have m (i) : (n₀ i:ℝ) ≤ (span (n₀ i):ℝ) := by unfold span;push_cast;linarith
  have e₁ : Paid F a X S :=
    ((r.pair q.snd.snd).pair d).seq
      (Fixed.left.fst.payRect Fixed.right.fst g _ z (fun i =>
       ⟨(m i).trans (ct i).1,(ct i).2.1,(mul_comm _ _).trans_le
         ((mul_le_mul_of_nonneg_left (m i) (by positivity)).trans (ct i).2.2)⟩))
  have r' := q.fst.pair d.fst
  have e₂ := ((y.fst.pair e₁).pair r').seq ((paid_trace δ v X).mono w)
  have e₃ := ((y.snd.fst.pair e₂).pair r').seq ((paid_trace δ u _).mono w')
  exact ((d.pair r).pair (q.snd.snd.pair e₃)).seq (coverPaid _ z ct)

end NR15.Root.Court
