import NR53.InitLabPeriodIssuedBands
import NR53.InitLabPeriodCreateSlot
import NR53.InitLabPeriodStationed
import NR53.InitLabPeriodStopsLow
import NR53.InitLabPeriodStripAt
import NR53.InitLabPeriodCurrentLengths

/-! Descending a real branch cannot increase the row count after the pivot has been removed. Equal row sets use the enforced priority rule. -/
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

def TrimCells (γ : Fin n → Bool) (H : ℕ) (j : Fin n) (L : Set (Fin n)) :=
  ¬TwoAxes L → ((Bands.rows γ L).erase j).card+2 ≤ H

/-! Combine stop information with the erased row count. The two predicates stop at exactly the same height on every path. -/
def Tile (c : Stock F) (γ : Fin n → Bool) (H : ℕ) (j : Fin n) (L : Set (Fin n)) :=
  ((∀ i ∈ L, c.virtual i.val ≠ true) ∧ TrimCells γ H j L) ∨
    (¬TwoAxes L ∧ ∀ i ∈ L, c.virtual i.val = true ∧ c.mark i.val = 1)

theorem tile_fence (v : Fenced (c.levels n) (Stops c α γ s π H z) u L j)
    (w : Fenced (c.levels n) (fun j L => c.virtual j.val ≠ true → TrimCells γ H j L) u L j)
    (o : Tier μ γ u L j) : Fenced (c.levels n) (Tile c γ H) u L j := by
  induction v with
  | stop e p₁ =>
    refine .stop e ?_
    have d₀ := (w.splitAt.resolve_right (fun k => (k.1 _ o.here).ne (e _ o.here))).2
    cases p₁ with
    | pair _ r | kept _ r => exact .inl ⟨r,d₀ (r _ o.here)⟩
    | hidden h a₁ t₀ => exact .inr ⟨h,fun i b => ⟨a₁ _ b,t₀ _ b⟩⟩
  | more e _ ih =>
    have g₁ := (w.splitAt.resolve_left (fun k => (e _ o.here).ne (k.1 _ o.here))).2
    exact .more e (fun i t₀ => ih i t₀ (g₁ _ t₀) (o.down t₀ (fun a h => (Nat.zero_le _).trans_lt (e a h))))

theorem tiles (q : Stationed c b α D d H t N ρ old x) :
    Sheltered (c.levels n) (Tile c (Stock.columns n x) H) x :=
  fun i => tile_fence (q.partition i) (q.clearance i) (q.order i)

theorem tile_at (w : Fenced μ (Tile c γ H) u L j)
    (o : Tier ρ γ u L j) (e : i ∈ L) (v : c.virtual i.val = true) :
    ¬TwoAxes L ∧ c.mark i.val = 1 := by
  induction w with
  | stop _ p₁ =>
    rcases p₁ with x|y
    · exact (x.1 _ e v).elim
    exact ⟨y.1,(y.2 _ e).2⟩
  | @more u L j above _ ih =>
    have z₁ (k) (b₁ : k ∈ L) : 0 < (u k).2.1 := (Nat.zero_le _).trans_lt (above _ b₁)
    have l : (Pile.top (u i)).2.1 < n := by
      cases o with
      | flat _ _ y => exact ((z₁ _ e).ne (y i e).symm).elim
      | more _ _ _ a₁ => exact a₁ _ e
    let k := (⟨_,l⟩ : Fin n)
    have a₁ : i ∈ childAt u L k := ⟨e,rfl⟩
    have b₁ : (childAt u L k).Nonempty := ⟨i,a₁⟩
    have p₁ := ih k b₁ (o.down b₁ z₁) a₁
    exact ⟨fun ⟨a,b,y⟩ => p₁.1 ⟨a,b,fun d h => y _ h.1⟩,p₁.2⟩

/-! The same forest of stops after removing one virtual base from the marked strands. -/
def reducing (n : ℕ) (c : Stock F) (i : Fin n) :=
  c.mark i.val - (if c.virtual i.val then 1 else 0)

def trimmedPaths (c : Stock F) (u : Fin n → Pile F) :=
  fun i => clipped i.val (c.virtual i.val) (u i)

theorem clip_tile (w : Fenced (c.levels n) (Tile c γ H) u L j)
    (o : Tier ρ γ u L j) :
    Fenced (reducing n c) (Tile c γ H) (trimmedPaths c u) L j := by
  induction w with
  | stop h t₀ =>
    refine .stop ?_ t₀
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
    apply (ih k a₁ (o.down a₁ z₁)).change
    intro i e
    exact .inr (clip_above i.val _ (z₁ i e.1) (y i e.1)).2

theorem trim_station (q : Stationed c b α D d H t N ρ old x) :
    Sheltered (reducing n c) (Tile c (Stock.columns n x) H) (c.strip x) := by
  have eq : piles n (c.strip x) = trimmedPaths c (piles n x) := by
    funext i
    exact Stock.strip_at q.labels.size i
  intro i
  rw [eq]
  exact clip_tile (tiles q i) (q.order i)

/-! The clipped path length agrees with the parent path above its marked level. Its missing summand is the physical virtual marker. -/
theorem path_replay (k d : ℕ) (g : Pile F) (q : t ≤ d) :
    pathLength (replayUpper k d g) t = pathLength g t := by
  induction d generalizing g t with
  | zero => rw [Nat.eq_zero_of_le_zero q,path_zero,path_zero]
  | succ d ih =>
    cases t with
    | zero => rw [path_zero,path_zero]
    | succ t =>
      rw [over_succ,path_add,path_pop g,ih _ (by omega)]
      rw [over_height]
      omega

theorem clipped_above (v : c.virtual i.val = true → c.mark i.val = 1)
    (r : Pile F) :
    above (clipped i.val (c.virtual i.val) r) (reducing n c i) =
      above r (c.levels n i) := by
  unfold above reducing
  rw [clip_height]
  change _ = pathLength r (r.2.1-c.mark i.val)
  by_cases q : c.virtual i.val = true
  · rw [ite_eq_left q,clipped,ite_eq_left q,v q,Nat.sub_self,Nat.sub_zero,path_replay _ _ _ le_rfl]
  rw [ite_eq_right q,clipped,ite_eq_right q,Nat.sub_zero,Nat.sub_zero]

theorem cutoff (q : Stationed c b α D d H t N ρ old x)
    (v : c.virtual i.val = true) : c.mark i.val = 1 :=
  (tile_at (tiles q i) (q.order i) (i:=i) rfl v).2

theorem spent (q : Stationed c b α D d H t N ρ old x) (i : Fin n) :
    above (piles n (c.strip x) i) (reducing n c i) ≤ 4*D+t := by
  rw [Stock.strip_at q.labels.size,clipped_above (cutoff q)]
  exact (q.clock.time i).upper

theorem radius (q : Stationed c b α D d H t N ρ old x)
    (u₀ : PricesIn n c x len) (v : c.virtual i.val = true) :
    let g := piles n (c.strip x) i
    pathLength g g.2.1 ≤ 4*D+t ∧ 4*D < pathLength g g.2.1 + len i.val + t := by
  have e : c.levels n i = 1 := cutoff q v
  have y := q.clock.time i
  rw [e] at y
  dsimp only
  rw [Stock.strip_at q.labels.size,clip_height,ite_eq_left v,
    clipped,ite_eq_left v,path_replay _ _ _ le_rfl]
  refine ⟨y.upper,?_⟩
  have l₁ := y.lower one_ne_zero
  rw [through,path_next] at l₁
  rw [u₀ i v]
  exact l₁

end Bound

end NR53.Branched.Rescan.Period
