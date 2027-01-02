import NR15.Root.MdWide
import NR15.Root.MdInsides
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

def embed (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin (span n)) (Fin (span n)) F :=
  Matrix.of fun x y => if u : x.val < n then
    if v : y.val < n then A ⟨x.val,u⟩ ⟨y.val,v⟩ else 0 else 0

theorem embed_in (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    embed A (original n i) (original n j) = A i j := by
  rw [embed, Matrix.of_apply,dite_eq_left (show (original n i).val < n from i.isLt),
    dite_eq_left (show (original n j).val < n from j.isLt)]
  rfl

theorem off (h : x ∉ Set.range (original n)) : n ≤ x.val :=
  le_of_not_gt (fun r => h ⟨⟨_,r⟩,rfl⟩)

theorem embed_left (h : n ≤ x.val) : embed G x y = 0 := by
  rw [embed,Matrix.of_apply,dite_eq_right (not_lt.mpr h)]

theorem embed_right (h : n ≤ y.val) : embed G x y = 0 := by
  simp [embed,not_lt.mpr h]

theorem cross (h : n ≤ y.val) : broad G (original n i) y = 0 := by
  rw [broad,Matrix.of_apply,dite_eq_left (show (original n i).val < n from i.isLt),
    dite_eq_right (not_lt.mpr h)]

theorem broad_mul : broad (G*Z) = broad G * broad Z := by
  ext x y
  by_cases v : x ∈ Set.range (original n)
  · obtain ⟨i,rfl⟩ := v
    rw [left_in]
    by_cases u : y ∈ Set.range (original n)
    · obtain ⟨j,rfl⟩ := u
      simp [Matrix.mul_apply]
    simp [cross (off u)]
  rw [left_out (off v),broad_out (off v),broad_out (off v)]

theorem embed_product : embed (G*Z) = broad G * embed Z := by
  ext x y
  by_cases v : x ∈ Set.range (original n)
  · obtain ⟨i,rfl⟩ := v
    rw [left_in]
    by_cases u : y ∈ Set.range (original n)
    · obtain ⟨j,rfl⟩ := u
      simp [Matrix.mul_apply,embed_in]
    simp [embed_right (off u)]
  rw [left_out (off v),embed_left (off v),embed_left (off v)]

theorem embed_transpose : embed (Gᵀ) = (embed G)ᵀ := by
  ext x y
  simp only [Matrix.transpose_apply,embed,Matrix.of_apply]
  split_ifs <;> rfl

theorem embed_transport : embed (Repair.transport G Z) =
    Repair.transport (broad G) (embed Z) := by
  rw [Repair.transport,← Matrix.transpose_transpose (G*Z*Gᵀ),Matrix.transpose_mul,
    Matrix.transpose_transpose,embed_transpose,embed_product,embed_transpose,
    Matrix.transpose_mul,Matrix.transpose_transpose,embed_product]
  rfl

theorem transport_sum {J : Type} [Fintype J] [DecidableEq J]
    (A B C : Matrix J J F) :
    Repair.transport A (B+C) = Repair.transport A B + Repair.transport A C := by
  rw [Repair.transport,Matrix.mul_add,Matrix.add_mul];rfl

variable [NeZero n]
local instance span_nonzero : NeZero (span n) := ⟨by unfold span;have := NeZero.ne n;omega⟩

theorem broad_dual (P : (Fin n → F) →ₗ[F] (Fin n → F)) :
    dual (Circuit.extend (original n) P) = broad (dual P) := by
  ext x y
  rw [dual_coefficient]
  by_cases v : x ∈ Set.range (original n)
  · obtain ⟨i,rfl⟩ := v
    by_cases u : y ∈ Set.range (original n)
    · obtain ⟨j,rfl⟩ := u
      rw [extend_value,take_axis,broad_in,dual_coefficient]
    have k : (original n) i ≠ y := fun e => u ⟨i,e⟩
    rw [extend_row u,cross (off u)]
    simp [axis,Pi.single_apply,Ne.symm k]
  rw [extend_out v,broad_out (off v)]
  simp [axis,Pi.single_apply,eq_comm]

theorem embed_pad (A : Form F (Fin n → F)) :
    Spin.physical (Pad (original n) A) = embed (Spin.physical A) := by
  ext x y
  change A.val (Crop.take F (original n) (axis F x)) (Crop.take F (original n) (axis F y)) = _
  by_cases v : x ∈ Set.range (original n)
  · obtain ⟨i,rfl⟩ := v
    rw [take_axis]
    by_cases u : y ∈ Set.range (original n)
    · obtain ⟨j,rfl⟩ := u
      rw [take_axis,embed_in];rfl
    rw [take_out u,map_zero,embed_right (off u)]
  rw [take_out v,map_zero,LinearMap.zero_apply,embed_left (off v)]

def primal (G : Matrix (Fin n) (Fin n) F) :=
  Matrix.toLin' Gᵀ

theorem image (G : Matrix (Fin n) (Fin n) F) : dual (primal G) = G := by
  rw [primal,dual,LinearMap.toMatrix'_toLin',Matrix.transpose_transpose]

theorem primal_axis (G : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    primal G (axis F i) j = G i j := by
  rw [← dual_coefficient,image]

theorem primary (d : Block X G) (i : Fin n) (t : i ∉ X) : primal G (axis F i) = axis F i := by
  ext j
  rw [primal_axis,d.outer (.inl t)]
  simp [Matrix.one_apply,axis,Pi.single_apply,eq_comm]

theorem reaches (d : Block X G) (i : Fin n) (t : i ∉ X) (x : Fin n → F) :
    primal G x i = x i := by
  rw [← dual_apply,image,Matrix.mulVec,dotProduct]
  simp [d.outer (.inr t),Matrix.one_apply]

def part (G : Matrix (Fin n) (Fin n) F) :=
  Circuit.direct (original n) (primal G) (emptyForm F _)

theorem part_grid (A : Form F (Fin (span n) → F)) :
    Spin.physical ((part G).add A) =
      Repair.transport (broad G) (Spin.physical A) := by
  rw [Part.add,physical_sum,physical_pull,show (part G).transfer =
      Circuit.extend (original n) (primal G) from rfl,broad_dual,image,
    show Spin.physical (part G).contact = 0 from rfl,zero_add]

theorem part_quiet (d : Block X G) :
    Quiet ((original n) '' X) (part G) :=
  Quiet.direct (primary d) (reaches d) (fun _ _ => rfl) (fun i v => ⟨i,v,rfl⟩)

theorem part_pad (G : Matrix (Fin n) (Fin n) F) (A : Form F (Fin n → F)) :
    initial emb (A.pull (primal G)) = (part G).add (initial emb A) := by
  apply Spin.form_ext
  intro i j
  change Spin.physical (initial emb (A.pull (primal G))) i j =
    Spin.physical ((part G).add (initial emb A)) i j
  rw [part_grid,Ledger.initial,Ledger.initial,show ∀ T : Form F (Fin n → F), Pad emb T = T from fun _ => rfl,
    show ∀ T : Form F (Fin n → F), Pad emb T = T from fun _ => rfl,
    embed_pad,embed_pad,physical_pull,image,embed_transport]

theorem shift (q : Quiet O U) (d : Block X G)
    (u : Disjoint O ((original n) '' X)) (A : Form F (Fin (span n) → F)) :
    U.add ((part G).add A) = (part G).add (U.add A) := by
  rw [← Part.serial_add,← Part.serial_add,q.commute (part_quiet d) u]

theorem stages_local (v : Isolated β.sockets β E D₀) (ls : List I) :
    Quiet (⋃ g, β.sockets.cell β.area g) (stages β.sockets β E D₀ ls) := by
  refine Quiet.serial (Quiet.series fun g _ =>
      (v.old g).more (Set.subset_iUnion _ g)) ?_
  refine Quiet.serial (Quiet.series fun g _ => (v.src g).more (Set.subset_iUnion _ g)) ?_
  refine Quiet.serial (Quiet.series fun g _ => (v.body g).more (Set.subset_iUnion _ g)) ?_
  exact Quiet.serial (Quiet.series fun g _ => (v.add g).more (Set.subset_iUnion _ g))
    (Quiet.series fun g _ => (v.dst g).more (Set.subset_iUnion _ g))

theorem contact_shift (v : Isolated β.sockets β E D₀) (d : Block X G)
    (u : ∀ g, Disjoint (β.area g) X) (A : Form F (Fin n → F)) :
    Spin.physical (contactForm β.sockets β E D₀ ls (Pad emb (A.pull (primal G)))) =
    Repair.transport (broad G) (Spin.physical (contactForm β.sockets β E D₀ ls (Pad emb A))) := by
  have c : Disjoint (⋃ g, β.sockets.cell β.area g) ((original n) '' X) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨i,a,rfl⟩
    obtain ⟨g,h⟩ := Set.mem_iUnion.mp h
    exact Set.disjoint_left.mp (u g) ((β.sockets.plain ..).mp h) a
  rw [← part_grid]
  change Spin.physical ((stages β.sockets β E D₀ ls).add (initial emb (A.pull (primal G)))) = _
  rw [part_pad,shift (stages_local v ls) d c]
  rfl


end NR15.Root.Court
