import NR15.Root.MdPreform
import NR15.Root.MdSwapEq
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


theorem in_original : (original n) i ∈ (mov) ↔ i ∈ Y₀ := by
  simp only [wholeList,List.mem_append,List.mem_map,List.mem_reverse,β.sockets.contains]
  constructor
  · rintro (⟨j,a,h⟩|⟨g,_,h|h⟩)
    · have p : j=i := (original n).injective h
      exact p ▸ a
    · exact (β.sockets.newDst g ⟨i,h⟩).elim
    exact (β.sockets.newSrc g ⟨i,h⟩).elim
  exact fun a => .inl ⟨i,a,rfl⟩

theorem broad_block (v : Block X G) :
    Block ((original n) '' X) (broad G) := by
  intro i j h
  rw [Matrix.sub_apply,Matrix.one_apply] at h
  by_cases t : i ∈ Set.range (original n)
  · obtain ⟨i,rfl⟩ := t
    by_cases p : j ∈ Set.range (original n)
    · obtain ⟨j,rfl⟩ := p
      simp only [broad_in,(original n).injective.eq_iff] at h
      have f : (G-1) i j ≠ 0 := by rw [Matrix.sub_apply,Matrix.one_apply];exact h
      exact ⟨⟨_,(v _ _ f).1,rfl⟩,⟨_,(v _ _ f).2,rfl⟩⟩
    have d : (original n) i ≠ j := fun e => p ⟨_,e⟩
    exact (h (by rw [cross (off p),ite_eq_right d,sub_zero])).elim
  exact (h (by rw [broad_out (off t),sub_self])).elim

theorem broad_range (G : Matrix (Fin n) (Fin n) F) :
    Block (Set.range (original n)) (broad G) := by
  simpa only [Set.image_univ] using broad_block
    (show Block Set.univ G from fun _ _ _ => ⟨trivial,trivial⟩)

theorem broad_free (v : Block {i | i ∉ Y₀} G) :
    Block {i | i ∉ (mov)} (broad G) := by
  apply Inside.widen (broad_block v)
  rintro _ ⟨i,h,rfl⟩
  exact mt in_original.mp h

theorem reduced (G : Matrix (Fin n) (Fin n) F) :
    (Repair.transport (broad G) K).submatrix (original n) (original n) =
      Repair.transport G (K.submatrix (original n) (original n)) := by
  rw [(broad_range G).congruent]
  have b : (broad G).submatrix (original n) (original n) = G := by ext;simp
  rw [b]

theorem moved (v : Block {i | i ∉ Y₀} G)
    (e : Flip.Encodes board (Repair.transport (broad G) (Spin.physical F₁)) (χ₀))
    (c : Flip.Correct (Ledger.request a₀ R₀ m) (Spin.physical F₁) (χ₀) (mov)) :
    Flip.Correct (Ledger.request a₀ board m)
      (Spin.physical (F₁.pull (primal (broad G)))) (χ₀) (mov) := by
  rw [physical_pull,image]
  obtain ⟨K,_,_,p,_⟩ := Spin.root c.nodup c.legal
  exact ⟨e,c.mask,c.nodup,Contact.corner_regular (Pivot.swap (broad_free v)
    (p.equations c.src.alt c.nodup c.legal))⟩

theorem reaped (v : Closing a₀ emb β D₀ k σ A)
    (q : Block {i | i ∉ Y₀} G)
    (e : Flip.Encodes board (Repair.transport (broad G) (Spin.physical F₁)) (χ₀))
    (c : Flip.Correct (Ledger.request a₀ R₀ m) (Spin.physical F₁) (χ₀) (mov))
    (o : Flip.Encodes (Ledger.checkout a₀ R₀ m) (Spin.physical T)
      (finalColor a₀.screen β D₀ ls emb Y₀)) :
    Flip.Encodes (Ledger.checkout a₀ board m)
      (Repair.transport G (Spin.physical T)) (finalColor a₀.screen β D₀ ls emb Y₀) := by
  have t := moved q e c
  obtain ⟨K,_,_,p,_⟩ := Spin.root c.nodup c.legal
  have b : (Spin.physical K).submatrix (original n) (original n) = Spin.physical T := by
    let H := K.pull (Crop.incl F (original n))
    have hc : (Spin.physical K).submatrix (original n) (original n) = Spin.physical H := by
      ext i j
      change K.val (axis F (original n i)) (axis F (original n j)) =
        K.val (Crop.incl F (original n) (axis F i)) (Crop.incl F (original n) (axis F j))
      rw [Crop.incl_axis,Crop.incl_axis]
    have h := v.trimmed (Flip.correct c p (K.table_alt _)) (K₁:=H) hc
    rw [hc]
    ext i j
    exact (h.read i j).symm.trans (o.read i j)
  have d : Spin.physical (T.pull (primal G)) = Repair.transport G (Spin.physical T) := by
    rw [physical_pull,image]
  rw [← d]
  apply v.checkout t
  intro R w
  rw [physical_pull,image] at w
  have s := Pivot.swap (broad_free (β:=β) (ls:=ls) q) (p.equations c.src.alt c.nodup c.legal)
  rw [w.unique (s.principal e.alt),d]
  exact (reduced G).trans (congrArg (Repair.transport G) b)

def ghost (F₁ : Form F (Fin (span n) → F)) (a : Mem Bool) : Flip.Board F :=
  (span n,a,fun i j => if p : i < span n then
    if q : j < span n then Spin.physical F₁ ⟨_,p⟩ ⟨_,q⟩ else 0 else 0)

theorem ghost_valid (χ : Fin (span n) → Bool)
    (u : ∀ i : Fin (span n), B i.val = χ i)
    (c : Graded (Spin.physical F₁) χ Bool.not) :
    Flip.Encodes (ghost F₁ B) (Spin.physical F₁) χ := by
  refine ⟨rfl,u,?_,Form.table_alt _ _,c⟩
  intro i j h
  dsimp only [ghost]
  rw [dite_eq_left i.isLt,dite_eq_left j.isLt]

theorem ghost_at (z : Saved β θ π Γ E Q₀)
    (t : CutList ls) (fr : Frozen β E W P)
    (v : Closing a₀ emb β D₀ k σ A)
    (b₁ : β.side = signs (dark))
    (g : Graded W (dark) Bool.not) :
    Flip.Encodes (ghost ((back) A) (F₀).2.1) (K₀) (χ₀) := by
  refine ghost_valid _ (v.front t).color ?_
  change Graded (Spin.physical (contactForm β.sockets β E D₀ ls (Pad emb A))) _ _
  rw [← before_eq]
  exact (z.preserves v fr b₁ g t).add (v.front t).graded


end NR15.Root.Court
