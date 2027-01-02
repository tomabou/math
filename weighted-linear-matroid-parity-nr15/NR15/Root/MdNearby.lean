import NR15.Root.MdStature
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Needles
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {x : Wave F} {V₀ : Mem (Pile F)} {Z₀ : List (Fin x.width)} {b₀ : Mem Bool}
def Nearby (χ : Fin n → Bool) (κ : Replace.Packet F) (D : Postorder.Split.Table) :=
  ∀ i : Fin n, ∀ a : ℕ, #((range D.1).filter fun t =>
    (Bands.rows χ (Old.area n κ (Runs.tip D t))).card ≤ a ∧ i ∈ Old.area n κ (Runs.tip D t))
      ≤ 4*a+13

omit [NeZero n] in
theorem rows_eq (χ : Fin n → Bool) (L : Set (Fin n)) :
    Weave.dark χ L = ((Bands.rows χ L).card : ℤ) := by
  rw [Weave.dark,Bands.rows,← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases q : i ∈ L <;> simp [q]

theorem dark_count {η : Fin n → Bool} {ν : Replace.Packet F}
    (v : Weave.Match χ κ k η ν l) (z : #(Bands.rows η (Old.area n ν l)) ≤ a) :
    #(Bands.rows χ (Old.area n κ k)) ≤ a+2 := by
  have u := v.symm.drift
  rw [rows_eq,rows_eq] at u
  omega

theorem sparse [NeZero x.width] {η : Fin x.width → Bool}
    (g : Wave.Eligible x V₀ d Z₀)
    (v : Weave.Shadow (Bands.colors x.width x.board.2.1) x.job.1 η x.job.refreshed) :
    Nearby η x.job.refreshed x.notes := by
  intro i a
  have q := short_visits g.valid (a+2) i
  apply le_trans _ (q.trans (le_of_eq (by omega)))
  have r := once_plan g.valid
  have b := (NR53.Postorder.Split.Pages.outline g.valid.compact).proper
  let m := NR53.Postorder.Split.Pages.build x.board.2.1 x.job
  have h (k : ℕ) (e : k < x.notes.1) :
      Runs.tip x.notes k = finalPos m k := by
    have u : pt x.notes (k+1) = finalPos m k + 1 := final_next b r e
    rw [Runs.tip,u,Nat.add_sub_cancel]
  apply card_le_card_of_injOn (Runs.tip x.notes)
  · intro k t
    obtain ⟨e,l,w⟩ := mem_filter.mp t
    have y := mem_range.mp e
    have z := (Pages.Compressed.survey_blocks g.valid).room y
    have s := v.2 _ z
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr z,z,?_,k,y,(h _ y).symm⟩,dark_count (n:=x.width) s l⟩
    show i ∈ Old.area x.width x.job.1 (Runs.tip x.notes k)
    erw [s.area]
    exact w
  intro k t l u eq
  have q := Pages.Compressed.survey_blocks g.valid
  rcases lt_trichotomy k l with y|y|y
  · have w := mem_range.mp (mem_filter.mp u).1
    exact ((lt_of_lt_of_le (q.ordered y w) (q.lower w)).ne eq).elim
  · exact y
  have w := mem_range.mp (mem_filter.mp t).1
  exact ((lt_of_lt_of_le (q.ordered y w) (q.lower w)).ne eq.symm).elim

omit [NeZero n] in
theorem light_rows (d : ¬heavy n κ b₀ (sort N H a) k) (p : 0 < N) :
    #(Bands.rows (Bands.colors n b₀) (Old.area n κ k)) ≤ a :=
  le_of_not_gt (fun y => d (crowded y p))

def Locates (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) (pick : ℕ → Prop)
    (i : Fin n) (t : ℕ) :=
  ∃ k, pt D t ≤ k ∧ k < pt D (t+1) ∧ pick k ∧ i ∈ Old.area n κ k

variable {pick : ℕ → Prop}

def Down (n : ℕ) (κ : Replace.Packet F) (pick : ℕ → Prop) :=
  ∀ k < κ.1, ∀ l < κ.1, Old.area n κ k ⊆ Old.area n κ l → pick l → pick k

omit [NeZero n] in
theorem down : Down n κ (fun k => ¬heavy n κ b₀ (sort N H a) k) :=
  fun _ _ _ _ g h v => h (upward _ _ g v)

theorem in_last (v : Raw n χ κ D p₀) (b : t < D.1) (g : Locates n κ D pick i t) :
    i ∈ Old.area n κ (Runs.tip D t) := by
  obtain ⟨k,s,h,_,e⟩ := g
  exact v.inclusion b s (Nat.le_sub_one_of_lt h) (v.blocks.next b).le e

theorem reached_earlier (v : Raw n χ κ D p₀) (p : Down n κ pick)
    (a : t < k) (b : k < D.1) (w : Locates n κ D pick i t) (g : Locates n κ D pick i k) :
    pick (Runs.tip D t) := by
  obtain ⟨l,s,h,f,e⟩ := g
  have q := h.trans_le (v.blocks.upper b)
  have r := (v.blocks.ordered a b).trans_le s
  exact p _ (r.trans q) _ q (v.nested r.le q (in_last v (a.trans b) w) e) f

theorem low_slope (v : Raw n (Bands.colors n b₀) κ D p₀)
    (z : Nearby (Bands.colors n b₀) κ D) (p : 0 < N) (i : Fin n) (a H : ℕ) :
    #((range D.1).filter (Locates n κ D (fun k => ¬heavy n κ b₀ (sort N H a) k) i))
      ≤ 4*a+14 := by
  let R := (range D.1).filter (Locates n κ D (fun k => ¬heavy n κ b₀ (sort N H a) k) i)
  change #R ≤ _
  by_cases e : R.Nonempty
  · let l := R.max' e
    have s := R.max'_mem e
    change l ∈ R at s
    obtain ⟨f,g⟩ := mem_filter.mp s
    let B := (range D.1).filter fun t =>
      (Bands.rows (Bands.colors n b₀) (Old.area n κ (Runs.tip D t))).card ≤ a ∧
        i ∈ Old.area n κ (Runs.tip D t)
    have h : R ⊆ insert l B := by
      intro t y
      obtain ⟨b,w⟩ := mem_filter.mp y
      rcases (R.le_max' t y).eq_or_lt with r|r
      · exact mem_insert.mpr (Or.inl r)
      have q := reached_earlier v down r (mem_range.mp f) w g
      exact mem_insert.mpr (Or.inr (mem_filter.mpr
        ⟨b,light_rows q p,in_last v (mem_range.mp b) w⟩))
    exact (card_le_card h).trans ((card_insert_le ..).trans (Nat.succ_le_succ (z i a)))
  rw [Finset.not_nonempty_iff_eq_empty.mp e,card_empty]
  exact Nat.zero_le _

end NR15.Root.Needles
