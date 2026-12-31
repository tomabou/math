import NR53.InitLabPeriodTileTime
import NR53.InitLabPeriodStopsLow

/-! A subtree with few rows is covered at every level. At a reversal each branch retains its row count minus the pivot sign. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Phys.Reader Wedge.Recover
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m H d t N : ℕ}
  {i j a k : Fin n} {L K : Set (Fin n)} {s p π r : Fin n → ℤ}
  {u g z z' : Fin n → Pile F} {B : Plate F n} {P : FamilyOut F (Fin n)}
  {γ : Fin n → Bool} {root : Fin n → Fin n} {c : Stock F} {t₁ : Palette n m}
  {A : Tagged F (Fin n) (Fin m)} {α : Fin n → Fin m → Prop}
  {μ ρ : Fin n → ℕ} {σ τ : Fin n → Set (Fin n) → Prop}
  {x y : Cabinet F}
variable [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ G}
  {S : Set G} {pieces : G → FamilyOut F (Fin n)}
variable {π' : Fin n → ℤ} {M : Set (Fin n)}
open Ordinary Recovery.Extract Substitute.Pool
variable {r₀ : ℕ} {q : Selection r₀} {ℓ : Layout m q n} {b : Addr}
  {u₀ : Mem ℕ} {y₀ : Tableau F} {D : ℕ}
open Packing Tables Phys.Bands.Level Matrix
variable {l : IndexStack F} {a₀ : Tables} {C : Matrix (Fin n) (Fin n) F}
  {f : Fin n → Prop} {I : Type*} {T₀ : I → ℝ}
variable {old : Cabinet F} {z₀ : Depot F} {stepCount : ℕ}
open Phys.Bands
variable {h₀ : ℕ} {len : Mem ℕ}
namespace Bound

def Bequest (γ : Fin n → Bool) (H : ℕ) (j : Fin n) (L : Set (Fin n)) :=
  ¬TwoAxes L → (Bands.rows γ L).card + 3 ≤ H + (if γ j then 2 else 0)

theorem Bequest.trim (v : Bequest γ H j L) (h : j ∈ L) : TrimCells γ H j L := by
  intro w
  have e := v w
  have y := card_le_card (erase_subset j (Bands.rows γ L))
  split at e
  next a =>
    have u₁ : j ∈ Bands.rows γ L := Bands.in_rows.mpr ⟨h,a⟩
    have z₁ : 0 < (Bands.rows γ L).card := card_pos.mpr ⟨j,u₁⟩
    rw [card_erase_of_mem u₁]
    omega
  omega

def PrefixEq (u g : Pile F) :=
  u.2.1 = g.2.1 ∧ ∀ k < u.2.1, u.2.2 k = g.2.2 k

theorem PrefixEq.prev {u g : Pile F} (v : PrefixEq u g) :
    PrefixEq (Pile.pop u) (Pile.pop g) :=
  ⟨congrArg (·-1) v.1,fun _ e => v.2 _ (e.trans_le (Nat.sub_le _ _))⟩

theorem PrefixEq.key {u g : Pile F} (v : PrefixEq u g) (h : 0 < u.2.1) :
    Pile.top u = Pile.top g := by
  rw [Pile.top,Pile.top,← v.1,v.2 _ (show u.2.1-1 < u.2.1 by omega)]

inductive Covered (γ : Fin n → Bool) (H : ℕ) :
    (Fin n → Pile F) → Set (Fin n) → Fin n → Prop
  | small {u : Fin n → Pile F} {L : Set (Fin n)} {j : Fin n}
      (light : TwoAxes L ∨ (Bands.rows γ L).card+3 ≤ H) : Covered γ H u L j
  | node {u : Fin n → Pile F} {L : Set (Fin n)} {j : Fin n}
      (active : ∀ i ∈ L, 0 < (u i).2.1)
      (account : Bequest γ H j L)
      (next : ∀ k, (childAt u L k).Nonempty →
        Covered γ H (Bands.lower u) (childAt u L k) k) : Covered γ H u L j

theorem Covered.current (e : Covered γ H u L j) : Bequest γ H j L := by
  cases e with
  | small r => exact fun v => (r.resolve_left v).trans (Nat.le_add_right _ _)
  | node _ z₁ _ => exact z₁

theorem Covered.change (e : Covered γ H u L j)
    (w : ∀ i ∈ L, PrefixEq (u i) (g i)) : Covered γ H g L j := by
  induction e generalizing g with
  | small r => exact .small r
  | @node u L j a₁ r _ ih =>
    refine .node (fun i m => (a₁ i m).trans_eq (w i m).1) r ?_
    intro k b₁
    have y : childAt g L k = childAt u L k := by
      ext i
      refine and_congr_right fun t₀ => ?_
      rw [(w i t₀).key (a₁ _ t₀)]
    rw [y] at b₁ ⊢
    exact ih k b₁ (fun i m => (w _ m.1).prev)

/-! A marked cover depends only on the saved cells below the cut. Numerical movement and clipping preserve these real entries. -/
theorem Covered.down (q : Covered γ H u L j) (h : B.Points u L)
    (a : B.Inside s j L P) (v : k ∈ centers B.pin L) :
    Covered γ H B.old (B.cell k) k := by
  cases q with
  | small r =>
    refine .small (r.imp ?_ ?_)
    · rintro ⟨x,y,e⟩
      exact ⟨x,y,fun _ m => e _ (a.subset _ v m)⟩
    exact fun e => (Nat.add_le_add_right
      (card_le_card (Bands.rows_sub (a.subset _ v))) _).trans e
  | node _ _ w =>
    have e := slice_eq h a v
    have y := w k ⟨k,e.symm ▸ (show k ∈ B.cell k from v.2)⟩
    rw [e] at y
    refine y.change ?_
    intro i m
    obtain ⟨_,t₀,p₁⟩ := h.from_old i (a.subset _ v m)
    exact ⟨t₀.symm,fun d l => (p₁ _ (l.trans_eq t₀.symm)).symm⟩

def Recorded (c : Stock F) (u g : Fin n → Pile F) (L : Set (Fin n)) :=
  ∀ i ∈ L, (u i).2.1 = c.mark i.val ∧ ∀ k < c.mark i.val, (u i).2.2 k = (g i).2.2 k

def Enough (c : Stock F) (γ : Fin n → Bool) (H : ℕ) (g : Fin n → Pile F)
    (j : Fin n) (L : Set (Fin n)) :=
  (∀ i ∈ L, c.virtual i.val ≠ true) →
    ∃ u, Recorded c u g L ∧ Covered γ H u L j

def Resilient (n : ℕ) (c : Stock F) (H : ℕ) (x : Cabinet F) :=
  Sheltered (c.levels n) (Enough c (Stock.columns n x) H (piles n x)) x

theorem Enough.change (e : Enough c γ H u j L)
    (w : ∀ i ∈ L, c.virtual i.val ≠ true → ∀ k < c.mark i.val,
      (u i).2.2 k = (g i).2.2 k) : Enough c γ H g j L := by
  intro real
  obtain ⟨z,f₁,y⟩ := e real
  exact ⟨_,fun i t₁ => ⟨(f₁ i t₁).1,fun k v =>
    ((f₁ _ t₁).2 k v).trans (w _ t₁ (real _ t₁) _ v)⟩,y⟩

theorem Enough.get (e : Enough c γ H u j L)
    (real : ∀ i ∈ L, c.virtual i.val ≠ true)
    (eq : ∀ i ∈ L, reducing n c i = (u i).2.1) : Covered γ H u L j := by
  obtain ⟨z,f₁,y⟩ := e real
  refine y.change ?_
  intro i m
  have p₁ := eq i m
  rw [reducing,ite_eq_right (real _ m),Nat.sub_zero] at p₁
  exact ⟨(f₁ _ m).1.trans p₁,fun k t₁ => (f₁ i m).2 k (t₁.trans_eq (f₁ _ m).1)⟩

theorem Fenced_enough (e : Fenced μ (Enough c γ H u) z L j)
    (w : ∀ i ∈ L, c.virtual i.val ≠ true → ∀ k < c.mark i.val,
      (u i).2.2 k = (g i).2.2 k) : Fenced μ (Enough c γ H g) z L j := by
  induction e with
  | stop a v => exact .stop a (v.change w)
  | more a _ ih => exact .more a (fun k q => ih k q (fun i m => w _ m.1))

/-! Clipping the virtual markers keeps the marked cover on each ordinary subtree. -/
theorem clip_enough (w : Fenced (c.levels n) (Tile c γ H) u L j)
    (f : Fenced (c.levels n) σ u L j)
    (o : Tier ρ γ u L j) :
    Fenced (reducing n c) σ (trimmedPaths c u) L j := by
  induction w with
  | stop h t₀ =>
    refine .stop ?_ (f.splitAt.resolve_right (fun t => (t.1 _ o.here).ne (h _ o.here))).2
    intro i b₁
    rw [trimmedPaths,clip_height,reducing]
    exact congrArg (fun a => a - (if c.virtual i.val then 1 else 0)) (h _ b₁)
  | @more u L j h f₁ ih =>
    have z₁ (i) (b₁ : i ∈ L) : 0 < (u i).2.1 := (Nat.zero_le _).trans_lt (h _ b₁)
    have s₁ : Fenced (c.levels n) (Tile c γ H) u L j := .more h f₁
    have y (i) (e : i ∈ L) (v : c.virtual i.val = true) : 1 < (u i).2.1 :=
      ((tile_at s₁ o e v).2.symm.trans_lt (h _ e))
    have key (k : Fin n) : childAt (trimmedPaths c u) L k = childAt u L k := by
      ext i
      refine and_congr_right fun e => ?_
      rw [trimmedPaths,(clip_above i.val _ (z₁ i e) (y i e)).1.data]
    refine .more ?_ ?_
    · intro i e
      rw [trimmedPaths,clip_height,reducing]
      have a : c.mark i.val < (u i).2.1 := h _ e
      split
      next v => have := y i e v;omega
      omega
    intro k a₁
    rw [key] at a₁ ⊢
    have g₁ := (f.splitAt.resolve_left (fun r => (h _ o.here).ne (r.1 _ o.here))).2
    apply (ih k a₁ (g₁ _ a₁) (o.down a₁ z₁)).change
    intro i e
    exact .inr (clip_above i.val _ (z₁ i e.1) (y i e.1)).2

theorem Resilient.trim (r : Resilient n c H x) (q : Stationed c b α D d H t N ρ old x) :
    Sheltered (reducing n c) (Enough c (Stock.columns n x) H (piles n (c.strip x))) (c.strip x) := by
  have eq : piles n (c.strip x) = trimmedPaths c (piles n x) := by
    funext i
    exact Stock.strip_at q.labels.size i
  intro i
  rw [eq]
  refine Fenced_enough (clip_enough (tiles q i) (r i) (q.order i)) ?_
  intro a _ real k _
  rw [trimmedPaths,clipped,ite_eq_right real]

end Bound

end NR53.Branched.Rescan.Period
