import NR15.Root.MdThreshold
import NR15.Root.MdTagged
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
variable {χ : Fin n → Bool} {pick : ℕ → Prop} {L : Layers}
local notation "fin" => Runs.tip D
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


local notation "loc" => address n L p₀

variable {p : Fin n}

open NR53.Nested
variable {b₀ : Mem Bool} {R : Grid F}

open NR53.Wedge.Spin.Deferred.Nested.Cut

/-- Integer threshold for the weighted support size.
The ratio of the dark and ordinary costs is N/(H*H). -/
def sort (N H a : ℕ) : Size := (N,H*H,N*a)

theorem sum_size (g : Mem Bool) (n : ℕ) :
    (∑ i : Fin n, if g i.val then 1 else 0) = Compact.Size g n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if g i then (1:ℕ) else 0)]
  simp [Compact.Size]

omit [NeZero n] in
theorem mass_eq (b : Mem Bool) (N H a : ℕ) (L : Set (Fin n)) :
    mass (sort N H a) (fun i => b i.val) L =
      (∑ i : Fin n, if b i.val = true ∧ i ∈ L then 1 else 0) * N +
      (∑ i : Fin n, if i ∈ L then 1 else 0) * (H*H) := by
  rw [Deferred.Nested.Cut.mass,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases e : b i.val <;> by_cases t : i ∈ L <;> simp [flavor,sort,e,t]

theorem whole_mass (b : Mem Bool) (N H a n : ℕ) :
    mass (sort N H a) (fun i : Fin n => b i.val) Set.univ = Compact.Size b n * N + n*(H*H) := by
  rw [mass_eq]
  simp only [Set.mem_univ,and_true,ite_true,sum_size,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]

theorem part_mass (b : Mem Bool) (N H a : ℕ) (κ : Replace.Packet F) (t : ℕ) :
    mass (sort N H a) (fun i : Fin n => b i.val) (Old.area n κ t) =
      (side n κ b t).1.1 * N + (side n κ b t).2.1 * (H*H) := by
  have q : (side n κ b t).1.1 = Compact.Size (red κ b t) n :=
    (Compact.built _ _).size
  have p : (side n κ b t).2.1 = Compact.Size (places κ t) n :=
    (Compact.built _ _).size
  rw [mass_eq,p,q,← sum_size,← sum_size]
  have e (i : Fin n) : i ∈ Old.area n κ t ↔ places κ t i.val = true := Iff.rfl
  simp only [red,Bool.and_eq_true,e]

theorem no_dark {d : Set (Fin n)} (z : ¬∃ i ∈ d, b₀ i.val = true)
    (e : d = zone k) : (side n κ b₀ k).1.1 = 0 := by
  subst d
  by_contra! u
  have t : 0 < Compact.count (Compact.build (red κ b₀ k) n) := Nat.pos_of_ne_zero u
  obtain ⟨w,h⟩ := (Compact.built _ _).valid _ t
  exact z ⟨⟨_,w⟩,(Bool.and_eq_true ..).mp h |>.2,(Bool.and_eq_true ..).mp h |>.1⟩

theorem scaled_small (r : 0 < N) (s : 0 < H) :
    Small n N κ b₀ (fun k => ¬heavy n κ b₀ (sort N H H) k) := by
  intro k _ p
  by_cases e : ∃ i ∈ zone k, b₀ i.val = true
  · have w : mass (sort N H H) (fun i => b₀ i.val) (zone k) ≤ N*H :=
      le_of_not_gt (fun j => p ⟨j,e⟩)
    rw [part_mass] at w
    have u : (side n κ b₀ k).1.1 ≤ H :=
      Nat.le_of_mul_le_mul_right (by rw [mul_comm H N];omega) r
    refine le_trans (Nat.mul_le_mul_right _ u) ?_
    apply Nat.le_of_mul_le_mul_right _ s
    rw [mul_comm H, mul_assoc]; omega
  rw [no_dark e rfl,zero_mul]
  exact Nat.zero_le _

variable {a₀ : Size}

theorem allowance (b : Fin n → Bool)
    (e : ∀ k < κ.1, pick k → big a₀ b (zone k)) (v : Depth n κ pick t) :
    #((range κ.1).filter pick) * a₀.2.2 ≤ mass a₀ b Set.univ * t := by
  let A := (range κ.1).filter pick
  have w : A.card * a₀.2.2 ≤ ∑ k ∈ A, mass a₀ b (zone k) := by
    rw [← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun k y =>
      (e k (mem_range.mp (mem_filter.mp y).1) (mem_filter.mp y).2).1.le
  apply w.trans
  simp only [Deferred.Nested.Cut.mass,Set.mem_univ,ite_true,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  simp only [A,filter_filter]
  exact Nat.mul_le_mul_left _ (v i)

theorem tall_count (r : 0 < N) (s : 0 < H) (a : n ≤ N) (b : Compact.Size b₀ n ≤ H*H)
    (e : ∀ k < κ.1, pick k → heavy n κ b₀ (sort N H H) k) (v : Depth n κ pick t) :
    #((range κ.1).filter pick) ≤ 2*H*t := by
  have q := allowance (a₀:=sort N H H) (fun i => b₀ i.val) e v
  rw [whole_mass] at q
  refine Nat.le_of_mul_le_mul_right (q.trans ?_) (show 0 < N*H from Nat.mul_pos r s)
  change _ ≤ _ * (N*H)
  calc
    _ ≤ (H*H*N+N*(H*H))*t := by gcongr
    _ = 2*H*t*(N*H) := by ring

theorem Partition.count (z₀ : Partition D pick L) (h : Raw n χ κ D p₀) :
    L.1 ≤ #((range κ.1).filter pick) := by
  rw [← card_range L.1]
  apply card_le_card_of_injOn (hi₀)
  · intro k t
    have e := mem_range.mp t
    exact mem_filter.mpr ⟨mem_range.mpr (z₀.bound h e),(z₀.last e).2.2⟩
  intro k u l v y
  have a := mem_range.mp u
  have b := mem_range.mp v
  rcases lt_trichotomy k l with q|q|q
  · exact ((z₀.ordered h q b).not_ge ((z₀.nonempty _ b).trans_eq y.symm)).elim
  · exact q
  exact ((z₀.ordered h q a).not_ge ((z₀.nonempty _ a).trans_eq y)).elim

end NR15.Root.Slice
