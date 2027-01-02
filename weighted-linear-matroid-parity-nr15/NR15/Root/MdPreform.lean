import NR15.Root.MdColdAdd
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

theorem number (B : Mem Bool) (n : ℕ) :
    Compact.Size B n = Ledger.tally (Bands.colors n B) := by
  rw [Pivot.rows,Ledger.tally,Fintype.card_subtype]

def leading (n N H a b M : ℕ) (κ : Replace.Packet F)
    (D : Split.Table) (p₀ : Mem ℕ) (b₀ m R : Mem Bool)
    (V : Grid F) (q : Flip.Board F) :=
  merge n q.2.1 R V (wide n N H a b M κ D p₀ b₀ m q.2.1 R q.2.2)

theorem setup (z : Saved β θ π Γ E Q₀)
    (t : CutList ls) (fr : Frozen β E W P)
    (v : Closing a₀ emb β D₀ k σ (A.pull (primal Z)))
    (d : Block X Z) (u : ∀ g, Disjoint (β.area g) X)
    (w : Shell.Permit n N H a b M κ D p₀ b₀)
    (o : Tidy.Order n N H a M Q κ D p₀ b₀ μ m)
    (steps : dual P = (T₀)) (b₁ : β.side = signs (dark))
    (g : Graded W (dark) Bool.not)
    (mask : ∀ i : Fin n, R i.val = true ↔ i ∈ (L₀))
    (whereAt : ∀ k < κ.1, Old.area n κ k ⊆ (L₀))
    (rows : Ledger.tally σ + 4*Fintype.card I ≤ 5*Compact.Size b₀ n)
    (cold : Match.Lined (dark)
      (Tidy.backed κ b₀ N H a μ (Carve.band β.area W)) V) :
    Flip.Encodes (leading n N H a b M κ D p₀ b₀ m R V (F₀))
      (Repair.transport (broad ((U₀)*Z)) (K₀)) (χ₀) := by
  have y := v.front t
  have f : Bands.colors (span n) (F₀).2.1 = (χ₀) := funext y.color
  have q : Match.Lined (Bands.colors (span n) (F₀).2.1)
      (Spin.physical ((pre) (A.pull (primal Z)))) (F₀).2.2 := by
    rw [f];exact y.row
  have p : ∀ i ∈ (L₀), b₀ i.val = (F₀).2.1 i.val := by
    intro i h
    obtain ⟨j,w⟩ := Set.mem_iUnion.mp h
    exact ((same_input v b₁ j i w).symm.trans (y.color (original n i)).symm)
  have r : Block (L₀) (U₀) := (Thin.supported w.raw
    (fun k h _ => whereAt k h) le_rfl).2
  have c : Target (L₀) (Road.lengthMap n N H a κ b₀ μ) b₀ (F₀).2.1 R := by
    refine target (r.same (Thin.supported w.raw (pick:=fun _ => True)
      (fun k h _ => whereAt k h) le_rfl).1) mask p ?_
    rw [number,f]
    exact (v.bounds t).2.trans rows
  have d₀ : Inside (L₀) (Carve.band β.area W) := by
    intro i j l
    rw [Carve.band,Matrix.of_apply] at l
    split at l
    · rename_i e
      obtain ⟨a,x,b⟩ := e
      exact ⟨Set.mem_iUnion.mpr ⟨a,x⟩,Set.mem_iUnion.mpr ⟨a,b⟩⟩
    exact (l rfl).elim
  have eq := equation (D₀:=D₀) z t fr v.valid d u A (U₀)
  rw [steps] at eq
  have l : Match.Lined (χ₀) (Repair.transport (broad ((U₀)*Z)) (K₀))
      (leading n N H a b M κ D p₀ b₀ m R V (F₀)).2.2 := by
    rw [← eq,← f]
    exact merge_lined c.move (fun i h => (c.home i).mpr h) (r.stays d₀) cold _
      (wide_ok w o c q) (fun i => (c.home i).mp)
  refine ⟨rfl,y.color,l,transport_alt _ (Form.table_alt _ _),?_⟩
  have ch : Graded (Spin.physical ((back) (A.pull (primal Z)))) (χ₀) Bool.not := by
    change Graded (Spin.physical (contactForm β.sockets β E D₀ ls (Pad emb _))) _ _
    rw [← before_eq]
    exact (z.preserves v fr b₁ g t).add y.graded
  rw [contact_shift (isolate β.sockets z.off v.valid) d u A] at ch
  rw [broad_mul,← transport_comp]
  refine (((align_filtered w.raw (m₀) le_rfl).2).broaden r ?_).aligned ch
  intro i h
  exact (p i h).trans (y.color (original n i))

theorem paid_leading {n₀ N₀ H₀ h₀ k₀ M₀ Q₁ : ι → ℕ}
    {l₀ m₁ : ι → Mem Bool} {A₀ : ι → Replace.Packet F}
    {f : ι → Split.Table} {p : ι → Mem ℕ}
    {ν : ∀ i, Fin (n₀ i) → Prop}
    (δ₀ : 0 < δ)
    (v : ∀ i, Shell.Qualified (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (A₀ i) (f i) (p i) (l₀ i))
    (u : ∀ i, Tidy.Order (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (Q₁ i) (A₀ i)
      (f i) (p i) (l₀ i) (ν i) (m₁ i))
    (V : ι → Grid F) (y : ι → Flip.Board F) (R : ι → Mem Bool) (ba : Budget S)
    (s₁ : ∀ i, Slice.price δ (N₀ i) (H₀ i) (M₀ i) ≤ S i)
    (s₂ : ∀ i, Tidy.bill δ (N₀ i) (H₀ i) (M₀ i) (Q₁ i) ≤ S i)
    (ex : ∀ i, Match.Room (n₀ i) (Compact.Size (l₀ i) (n₀ i)) (S i))
    (ey : ∀ i, Match.Room (span (n₀ i)) (Compact.Size (y i).2.1 (span (n₀ i))) (S i)) :
    Paid F (fun i => ((onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (A₀ i)
      (f i) (p i) (l₀ i) (V i),k₀ i,m₁ i),y i,R i))
      (fun i => leading (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (A₀ i)
        (f i) (p i) (l₀ i) (m₁ i) (R i) (V i) (y i)) S := by
  let Z := fun i => ((onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (A₀ i)
      (f i) (p i) (l₀ i) (V i),k₀ i,m₁ i),y i,R i)
  have x : Paid F Z Z S := Paid.input
  have A := x.fst.fst.fst
  have B := x.snd.fst.snd
  have C := B.fst.pair x.snd.snd
  have D := (((A.pair B.snd).pair x.fst.snd).pair C).seq
    (paid_wide δ₀ v u _ _ _ ba s₁ s₂ ex ey)
  exact ((A.fst.fst.pair C).pair (x.fst.fst.snd.pair D)).seq (paid_merge _ ba ey)


end NR15.Root.Court
