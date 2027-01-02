import NR15.Root.MdReap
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

theorem atlas (a : Raster F) (p : Grid F)
    (h : ∀ k < a.marked.1, ∀ j < a.len, p k j =
      Flip.cell a.source (a.map (a.marked.2 k)) (a.map j))
    (e : ∀ k < a.marked.1, ∀ j ≥ a.len, p k j = 0) :
    a.matrix = Flip.writeRows a.marked.2 p a.marked.1 := by
  have w (b : ℕ) (v : b ≤ a.marked.1) :
      Ledger.steps a.marked (fun _ => 0) a.row b = Flip.writeRows a.marked.2 p b := by
    induction b with
    | zero => rfl
    | succ b ih =>
      have eq : a.row (a.marked.2 b) = p b := by
        funext j
        by_cases g : j < a.len
        · rw [Raster.row,tab_in _ _ g,h _ v j g]
        rw [Raster.row,tab_out _ _ (le_of_not_gt g),e _ v j (le_of_not_gt g)]
      rw [show Ledger.steps a.marked (fun _ => 0) a.row (b+1) =
        store (Ledger.steps a.marked (fun _ => 0) a.row b) (a.marked.2 b) (a.row (a.marked.2 b)) from rfl,
        ih (by omega),eq]
      rfl
  exact w _ le_rfl

theorem ordinary_board (h : Ledger.Carries L₁ emb)
    (r : Raw n (dark) κ D p₀) (v : Flip.Encodes (n,b₀,V₁) G (dark))
    (u : Match.Lined (dark) (Tidy.backed κ b₀ N H a μ G) V)
    (e : ∀ i : Fin n, m i.val = true ↔ μ i) :
    (sourceRows n L₁ ((n,b₀,V₁),m)).matrix =
      Thin.gathered n N H a κ D p₀ b₀ m V := by
  rw [Thin.gathered_ok r v u e]
  apply atlas
  · intro k a j d
    change k < (enumerate m n).1 at a
    change j < n at d
    have t := ((enumerate_spec m n).valid k a).1
    change rectangle (enumerate m n).1 n _ k j =
      Flip.cell (n,b₀,V₁) (L₁.2.1 ((enumerate m n).2 k)) (L₁.2.1 j)
    rw [rectangle_in _ a d,
      show L₁.2.1 ((enumerate m n).2 k) = _ from h.label ⟨_,t⟩,
      show L₁.2.1 j = _ from h.label ⟨_,d⟩]
    rfl
  intro k a j d
  change k < (enumerate m n).1 at a
  change n ≤ j at d
  change rectangle (enumerate m n).1 n _ k j = _
  simp only [rectangle,tab_in _ _ a,tab_out _ _ d]

def window (n : ℕ) (J : Ids) (t : Flip.Board F) :=
  rectangle n J.1 fun i j => Flip.cell t (J.2 j) i

def closure (n : ℕ) (J : Ids) (t : Flip.Board F) (V : Grid F) :=
  rectangle J.1 (span n) fun j i =>
    if i<n then V i j else Flip.cell t (J.2 j) i

def double (n N H a : ℕ) (κ κ' : Replace.Packet F)
    (D D' : Split.Table) (p₀ p₁ : Mem ℕ) (b₀ b₁ m : Mem Bool) (J : Ids) (t : Flip.Board F) :=
  let E := trace n N H a J.1 κ D p₀ b₀ m (window n J t)
  trace n N H a J.1 κ' D' p₁ b₁ m E

def completeRows (n N H a : ℕ) (κ κ' : Replace.Packet F)
    (D D' : Split.Table) (p₀ p₁ : Mem ℕ) (b₀ b₁ m M₂ : Mem Bool) (t : Flip.Board F) :=
  let J := enumerate M₂ (span n)
  let R := double n N H a κ κ' D D' p₀ p₁ b₀ b₁ m J t
  Flip.writeRows J.2 (closure n J t R) J.1

theorem on_outer (g : Matrix (Fin n) (Fin n) F) (f : Fin (span n) → F)
    (i : Fin n) :
    (broad g *ᵥ f) (original n i) = (g *ᵥ (f ∘ original n)) i := by
  simp only [mulVec,dotProduct]
  symm
  apply Fintype.sum_of_injective (original n) (original n).injective
  · intro z h
    rw [cross (off h),zero_mul]
  intro k
  simp

theorem recovered (c : Block {i | ¬μ i} G)
    (e : ∀ i : Fin n, M₂ i.val = true ↔ μ i)
    (v : M₂ x.val = true) :
    (Repair.transport (broad G) K x) ∘ original n =
      G *ᵥ (K x ∘ original n) := by
  have l : x ∉ ((original n) '' {i | ¬μ i}) := by
    rintro ⟨i,h,rfl⟩
    exact h ((e i).mp v)
  funext j
  exact (Thin.entry (broad_block c) l (original n j)).trans (on_outer G (K x) j)

theorem double_ok (r : Raw n σ κ D p₀) (r' : Raw n σ' κ' D' p₁)
    (v : Flip.Encodes board (Repair.transport (W₁) K) (lit))
    (u : ∀ i : Fin n, m i.val = true ↔ μ i)
    (e : ∀ i : Fin n, M₂ i.val = true ↔ μ i)
    (l : x₁ < (J₀).1)
    (j : Fin (span n)) (k : j.val < n) :
    double n N H a κ κ' D D' p₀ p₁ b₀ b₁ m (J₀) board j.val x₁ =
      K ⟨_,((enumerate_spec M₂ (span n)).valid _ l).1⟩ j := by
  obtain ⟨f,w⟩ := (enumerate_spec M₂ (span n)).valid _ l
  let x : Fin (span n) := ⟨_,f⟩
  have h : column n (window n (J₀) board) x₁ = (Repair.transport (W₁) K x) ∘ original n := by
    funext i
    rw [Thin.column,window,rectangle_in _ i.isLt l]
    exact v.read x (original n i)
  have g : Block {i | ¬μ i} ((U₀)*(U₁)) :=
    (Thin.safe r).2.same (Thin.safe r').2
  have d := recovered (K:=K) (x:=x) g e w
  have p : column n (double n N H a κ κ' D D' p₀ p₁ b₀ b₁ m (J₀) board) x₁ =
      K x ∘ original n := by
    rw [double,trace_ok r' u _ l,trace_ok r u _ l,h,d,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc _ _ (_ * _),← Matrix.mul_assoc (Filtered.chain (Reel.step n κ) (m₀) κ.1) _ _, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (r.charge (m₀))), Matrix.one_mul,
      Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (r'.charge (pick₁))),Matrix.one_mulVec]
  exact congrFun p ⟨_,k⟩

theorem completed (r : Raw n σ κ D p₀) (r' : Raw n σ' κ' D' p₁)
    (v : Flip.Encodes board (Repair.transport (W₁) K) (lit))
    (z : Flip.Encodes R₀ K (lit))
    (u : ∀ i : Fin n, m i.val = true ↔ μ i)
    (e : ∀ i : Fin n, M₂ i.val = true ↔ μ i) :
    (Masks.direct (R₀,M₂)).matrix = completeRows n N H a κ κ' D D' p₀ p₁ b₀ b₁ m M₂ board := by
  rcases R₀ with ⟨l,c⟩
  have eq : l = span n := z.size
  subst l
  apply atlas
  · intro k t j d
    change k < (J₀).1 at t
    change j < span n at d
    have f := ((enumerate_spec M₂ (span n)).valid k t).1
    let x := (⟨_,f⟩ : Fin (span n))
    let y := (⟨_,d⟩ : Fin (span n))
    change closure n (J₀) board _ k j =
      Flip.cell (span n,c) (identities _ ((J₀).2 k)) (identities _ j)
    rw [closure,rectangle_in _ t d,identities_at d,identities_at f,
      show Flip.cell (span n,c) ((J₀).2 k) j = _ from z.read x y]
    by_cases p : j<n
    · rw [ite_eq_left p]; exact double_ok r r' v u e t y p
    rw [ite_eq_right p, show Flip.cell board ((J₀).2 k) j = _ from v.read x y]
    exact Pivot.fixed_entry (G:=(W₁)) (broad_block (X:={i | ¬μ i})
      ((Thin.safe r).2.same (Thin.safe r').2)) (by
        rintro ⟨i,a,g⟩
        have w : M₂ x.val = true := ((enumerate_spec M₂ (span n)).valid k t).2
        rw [← g] at w
        exact a ((e i).mp w)) (by rintro ⟨i,_,g⟩; apply p; change y.val<n; rw [← g]; exact i.isLt)
  intro k t j d
  change k < (J₀).1 at t
  change span n ≤ j at d
  change closure n (J₀) board _ k j = _
  simp only [closure,rectangle,tab_in _ _ t,tab_out _ _ d]

end NR15.Root.Court
