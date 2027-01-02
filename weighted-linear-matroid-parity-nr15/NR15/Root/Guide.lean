import NR15.Root.Bracket

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}

variable (store₀ : Stored K owner e χ v₁) (token : ∀ i, f₁ (e i) = f i)
  (rd : Reading pre a b w.wire w.pegs w.vec e χ)
  (s : Framed w) (s₁ : Stars K owner) (p₀ : Painted w K f χ price b)

variable {z₀ : Strip} {y : Vista} (st : StripAt w z₀) (vs : VistaAt w K f y)
    (g₀ : Gauged w K f Δ)

variable {lo hi : ℕ}

variable {r₁ d₁ : ℕ}
local notation "grid₀" => picture z₀ lo hi r₁ d₁
local notation "lz" => len z₀
local notation "slice₀" => min (lo+1) (len z₀)
local notation "packed" => chosen z₀ (len z₀)

structure Guide (w : Rack I F) (z : Strip) (lo hi r d : ℕ) : Prop where
  pos : 2 ≤ lo
  top : hi ≤ w.width
  thin : d ≤ r
  all : (signs z (len z)).card ≤ r
  base : (signs z (min (lo+1) (len z))).card ≤ d
  range : ∀ j ∈ w.via, anchor z j ≤ j ∧ j < edge z (anchor z j) ∧
    edge z (anchor z j) ≤ w.width
  same : ∀ j ∈ w.via, anchor z j ∈ w.via ∧ emit z (anchor z j) = color z (ptr z j)
  lower : ∀ j ∈ w.via, w.ptr (anchor z j) = w.ptr j ∧
      ∀ k ∈ w.pegs, anchor z j < w.first k → j < w.first k
  clipped : ∀ i ∈ w.pegs, w.width ≤ i → lo ≤ w.first i → w.first i < hi →
    w.first i = lo
  unique : ∀ i ∈ signs z (len z), ∀ j ∈ Ico i (edge z i), anchor z j = i

variable (guide : Guide w z₀ lo hi r₁ d₁)
include st guide

theorem Guide.represent (m : i ∈ signs z₀ lz) :
    i ∈ w.via ∧ anchor z₀ i = i ∧ edge z₀ i ≤ w.width := by
  obtain ⟨v,t⟩ := mem_filter.mp m
  simp only [emit,Bool.and_eq_true,decide_eq_true_eq] at t
  have a := mem_range.mp v
  rw [st.len] at a
  have b : i ∈ w.via := mem_Ico.mpr ⟨t.1.1,a⟩
  exact ⟨b,t.1.2,by simpa [t.1.2] using (guide.range i b).2.2⟩

theorem Guide.slot (m : i ∈ w.via) (v : i < n) (b : n ≤ lz)
    (q : color z₀ (ptr z₀ i) = true) :
    inverse packed (anchor z₀ i) < (signs z₀ n).card ∧
    (packed).2 (inverse packed (anchor z₀ i)) = anchor z₀ i := by
  apply located _ _ b
  exact mem_filter.mpr ⟨mem_range.mpr ((guide.range i m).1.trans_lt v),
    (guide.same _ m).2.trans q⟩

theorem Guide.shade (m : i ∈ w.via) :
    rank grid₀ i < r₁ ↔ color z₀ (ptr z₀ i) = true := by
  obtain ⟨l,p⟩ := mem_Ico.mp m
  change 1 < i at l
  rw [← st.len] at p
  change tab r₁ lz (labelAt z₀ r₁ packed) i < r₁ ↔ _
  rw [tab_in _ _ p]
  by_cases q : color z₀ (ptr z₀ i) = true
  · simpa [labelAt,l,q] using (guide.slot st m p le_rfl q).1.trans_le guide.all
  simp [labelAt,q]

theorem Guide.back (m : i ∈ w.via) (q : rank grid₀ i < r₁) :
    rank grid₀ i < (packed).1 ∧ sentry grid₀ (rank grid₀ i) = anchor z₀ i := by
  have z := (guide.shade st m).mp q
  obtain ⟨l,p⟩ := mem_Ico.mp m
  change 1 < i at l
  rw [← st.len] at p
  have t := guide.slot st m p le_rfl z
  change tab r₁ lz (labelAt z₀ r₁ packed) i < (packed).1 ∧
      (packed).2 (tab r₁ lz (labelAt z₀ r₁ packed) i) = _
  rw [tab_in _ _ p,(signs_ok z₀ lz).2]
  simpa [labelAt,l,z] using t

theorem Guide.narrow (m : i < slice₀) (q : rank grid₀ i < r₁) :
    rank grid₀ i < d₁ := by
  have p := m.trans_le (min_le_right _ _)
  change tab r₁ lz (labelAt z₀ r₁ packed) i < d₁
  change tab r₁ lz (labelAt z₀ r₁ packed) i < r₁ at q
  rw [tab_in _ _ p] at q ⊢
  unfold labelAt at *
  split at q
  · rename_i a
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    have t : i ∈ w.via := mem_Ico.mpr ⟨a.1,by rwa [← st.len]⟩
    simpa [labelAt,a] using (guide.slot st t m (min_le_right ..) a.2).1.trans_le guide.base
  omega

end NR15.Root.Roll
