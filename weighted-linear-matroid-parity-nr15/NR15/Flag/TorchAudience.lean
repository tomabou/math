import NR15.Flag.TorchFuture
/-! Exact enumeration of the row probes for a single update. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

open NR15.Tier.Fold (Slot Core Body top bot hub)
variable {q q₀ q₁ q₂ : Slot x} {p₀ : Level.Sound N x}

variable {a r₀ : Slot x} {d e : Bool} {y : Fold.Book F × ℕ × Bool}

theorem decode (h : i < 2*m) :
    ∃ a : Fin m, ∃ d, i = code a.val d := by
  refine ⟨⟨i/2,by omega⟩,decide (i%2=1),?_⟩
  simp only [code,decide_eq_true_eq]
  split <;> omega

theorem distinct (a b : ℕ) (c d : Bool) (v : code a c = code b d) :
    a = b ∧ c = d := by
  cases c <;> cases d <;> simp [code] at * <;> omega

theorem simple (y : Fold.Book F × ℕ × Bool) : Mix.simple (list y) :=
  fun _ h _ k => (enumerate_spec (active y) _).inject _ (mem_range.mp h) _ (mem_range.mp k)

theorem include_code (v : future p₀ q c a d) :
    code a.val d ∈ Tile.names (audience q c) := by
  have b : code a.val d < 2*(Level.directory x).1 := by
    have h : a.val < (Level.directory x).1 := a.isLt
    unfold code;split <;> omega
  obtain ⟨j,h,e⟩ := (enumerate_spec _ _).all _ b ((active_iff p₀).mpr v)
  exact mem_image.mpr ⟨j,mem_range.mpr h,e⟩

theorem member_iff (p : Level.Sound N x) :
    i ∈ Tile.names (audience q c) ↔
      ∃ a : Slot x, ∃ d, i = code a.val d ∧ future p q c a d := by
  constructor
  · rintro h
    obtain ⟨k,m,rfl⟩ := mem_image.mp h
    obtain ⟨h₀,e⟩ := (enumerate_spec (active (Fold.book x,q.val,c)) _).valid k (mem_range.mp m)
    obtain ⟨a,d,t⟩ := decode h₀
    rw [t] at e
    exact ⟨a,d,t,(active_iff p).mp e⟩
  rintro ⟨a,d,rfl,v⟩
  exact include_code v

theorem short_list {L : ℕ} (v : ∀ i, #(Ridge.height p₀ i) ≤ L) :
    (audience q c).1 ≤ 2*L := by
  let R := Ridge.height p₀ (hub p₀ q)
  let K := fun d => R.image (fun a => code a.val d)
  have h : Tile.names (audience q c) ⊆ K false ∪ K true := by
    intro i m
    obtain ⟨a,d,rfl,w⟩ := (member_iff p₀).mp m
    have e : a ∈ R := mem_filter.mpr ⟨mem_univ _,w.1.2 (Fold.home p₀ q)⟩
    have f : code a.val d ∈ K d := mem_image.mpr ⟨a,e,rfl⟩
    cases d
    · exact mem_union.mpr (.inl f)
    exact mem_union.mpr (.inr f)
  change (list (Fold.book x,q.val,c)).1 ≤ _
  rw [← (simple _).card,two_mul]
  exact (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_image_le.trans (v _)) (card_image_le.trans (v _))))

end NR15.Flag.Aux.Torch
