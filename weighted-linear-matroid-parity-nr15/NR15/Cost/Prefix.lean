import NR15.Cost.Visits

/-! A cost projection of a prefix of the NR53 digit transition system.
The geometric fee and the observed flips use the same transitions. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Cost
open NR53 Finset Real

variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p} {c : Fin p → ℤ}
  {X Y Z : Snapshot r p e} {b d : Counts} {l m : List ℕ}

theorem prefix_append (a : Snapshot.Prefix A c X Y b) (z : Snapshot.Prefix A c Y Z d) :
    Snapshot.Prefix A c X Z (b.append d) := by
  induction z with
  | start _ => simpa [Counts.append,Counts.zero] using a
  | @more Y' Z' g j _ act ih =>
    have assoc : b.append (g.append j) = (b.append g).append j := by
      simp only [Counts.append,add_assoc]
    rw [assoc]
    exact .more ih act

/-- A visit uses ordinary doubling at a price reached after a common
step, or a single exhaustive trial immediately following a shrink.
There is just one opening visit. -/
inductive High (A : Mat F r p) (c : Fin p → ℤ) (X : Snapshot r p e) :
    Snapshot r p e → Counts → List ℕ → Prop where
  | init {Y : Snapshot r p e} {b : Counts} {l : List ℕ} (pre : Snapshot.Prefix A c X Y b)
      (first : Doubles 1 l (X.live.card - Y.live.card)) : High A c X Y b l
  | step {Y Z : Snapshot r p e} {b d : Counts} {l m : List ℕ}
      (past : High A c X Y b l)
      (part : Snapshot.Prefix A c Y Z d)
      (big : √(r:ℝ) ≤ Y.live.card)
      (paid : Y.live.card ≤ d.area)
      (caps : Doubles 1 m (Y.live.card - Z.live.card)) :
      High A c X Z (b.append d) (l++m)
  | shrink {Y Z : Snapshot r p e} {b d : Counts} {l : List ℕ}
      (past : High A c X Y b l) (part : Snapshot.Prefix A c Y Z d)
      (special : 0 < d.special) : High A c X Z (b.append d) (l++[r])

theorem High.path (v : High A c X Y b l) : Snapshot.Prefix A c X Y b := by
  induction v with
  | init pre _ => exact pre
  | step _ part _ _ _ ih => exact prefix_append ih part
  | shrink _ part _ ih => exact prefix_append ih part

theorem card_le_rows (Y : Snapshot r p e) : Y.live.card ≤ r := by
  simpa using (Finset.card_le_univ Y.live)

theorem Doubles.mem_bound {g t : ℕ} (a : Doubles g l t) {v : ℕ} (i : v ∈ l) :
    g ≤ v ∧ v ≤ g+t := by
  induction a with
  | last _ => simp at i; omega
  | more _ ih =>
    simp only [List.mem_cons] at i
    rcases i with rfl | u
    · omega
    · have := ih u; omega

theorem High.mem (v : High A c X Y b l) (hr : 0 < r) {q : ℕ} (i : q ∈ l) :
    1 ≤ q ∧ q ≤ 2*r := by
  induction v with
  | init _ a =>
    have := a.mem_bound i
    have := card_le_rows X
    omega
  | @step W _ _ _ _ _ _ _ _ _ a ih =>
    rcases List.mem_append.mp i with u | u
    · exact ih u
    have := a.mem_bound u
    have := card_le_rows W
    omega
  | shrink _ _ _ ih =>
    rcases List.mem_append.mp i with u | u
    · exact ih u
    simp at u
    omega

def visitCredit (r : ℕ) (b : Counts) :=
  8 * √(r:ℝ) + 8 * ((b.area:ℝ)/√(r:ℝ)) + (b.special:ℝ)*√(r:ℝ)

theorem High.potential (v : High A c X Y b l) (hr : 0 < r) :
    roots l + 4*√(r:ℝ)*harm Y.live.card ≤
      visitCredit r b + 4*√(r:ℝ)*harm X.live.card := by
  have h : 0 < √(r:ℝ) := by positivity
  induction v with
  | @init W b l pre caps =>
    have hv : √(1+(↑(X.live.card-W.live.card:ℕ):ℝ)) ≤ 2*√(r:ℝ) := by
      rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity)]
      refine ⟨by positivity,?_⟩
      norm_num
      exact_mod_cast (show 1+(X.live.card-W.live.card) ≤ 4*r by
        have := card_le_rows X; omega)
    have hm := mul_le_mul_of_nonneg_left
      (harm_mono (card_le_card pre.account.sub)) (show 0 ≤ 4*√(r:ℝ) by positivity)
    have hp : 8*√(r:ℝ) ≤ visitCredit r b := by
      unfold visitCredit
      exact (le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    linarith only [caps.bounds.1,hv,hm,hp]
  | @step U V b d l m _ part big paid caps ih =>
    have hv := caps.visit (card_le_card part.account.sub) h big
    have u := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr paid) h.le
    have g : 0 ≤ (d.special:ℝ)*√(r:ℝ) := by positivity
    rw [roots_append]
    simp only [visitCredit,Counts.append,Nat.cast_add,add_div] at ih ⊢
    linarith only [ih,hv,u,g]
  | @shrink U V b d l _ part special ih =>
    have hm := mul_le_mul_of_nonneg_left (harm_mono (card_le_card part.account.sub))
      (show 0 ≤ 4*√(r:ℝ) by positivity)
    have hs : √(r:ℝ) ≤ (d.special:ℝ)*√(r:ℝ) :=
      le_mul_of_one_le_left h.le (by exact_mod_cast special)
    have a : 0 ≤ (d.area:ℝ)/√(r:ℝ) := by positivity
    rw [roots_append,roots_cons,roots_nil]
    simp only [visitCredit,Counts.append,Nat.cast_add,add_div] at ih ⊢
    linarith only [ih,hm,hs,a]

theorem area_to_root {r n : ℕ} (hr : 0 < r)
    (a : n ≤ 15000*r*logFactor r) :
    (n:ℝ) / √(r:ℝ) ≤ 15000*√(r:ℝ)*logFactor r := by
  rw [div_le_iff₀ (by positivity : 0 < √(r:ℝ))]
  calc
    _ ≤ 15000*(r:ℝ)*logFactor r := by exact_mod_cast a
    _ = _ := by
      conv => lhs; rw [← sq_sqrt (Nat.cast_nonneg (α:=ℝ) r)]
      ring

/-- J1 and J2 at every finite prefix, including the last empty trial. -/
theorem High.bounds (v : High A c X Y b l) (hr : 0 < r) {K : Selection p}
    (full : Completed A K ∅) (gap : 4*cost c K ≤ X.amount c + 12*r)
    (clean : X.marks = ∅) (small : X.vertices ≤ 2*r) :
    roots l ≤ 120116 * √(r:ℝ) * logFactor r ∧
    b.area + (b.added + b.removed) ≤ 15000*r*logFactor r ∧
    b.special ≤ 96*logFactor r := by
  obtain ⟨a,j,_⟩ := v.path.w6 full gap clean small
  refine ⟨?_,a,j⟩
  have k := v.potential hr
  have t := area_to_root hr (show b.area ≤ 15000*r*logFactor r by omega)
  have u := mul_le_mul_of_nonneg_right
    (show (b.special:ℝ) ≤ 96*logFactor r by exact_mod_cast j)
    (sqrt_nonneg (r:ℝ))
  have w := mul_le_mul_of_nonneg_left ((harm_mono (card_le_rows X)).trans (harm_log r))
    (show 0 ≤ 4*√(r:ℝ) by positivity)
  have y := mul_nonneg (show 0 ≤ 4*√(r:ℝ) by positivity) (harm_nonneg Y.live.card)
  have q := le_mul_of_one_le_right (sqrt_nonneg (r:ℝ))
    (show (1:ℝ) ≤ logFactor r by exact_mod_cast logFactor_pos r)
  unfold visitCredit at k
  linarith only [k,t,u,w,y,q]

end NR15.Cost
