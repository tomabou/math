import WLMI.Weights.ForestFit
import WLMI.Weights.ChainCost

/-! # Residual fitting on the graph of price classes -/
noncomputable section
namespace WLMI.Flag
open Finset Function Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {n b J : ℕ}
  {p u : Price n} {w : Wt n} {d : ℝ}

def representativeAt (p : Price n) (x : ℝ) (j : Fin (n+n)) : Cand (Fin (n+n)) :=
  if p (untag j) = x then Option.some (0,j) else none
def vertex (p : Price n) (i : Color (Fin n)) :=
  ((scan (representativeAt p (p i))).getD (0,tag i)).2

theorem has_vertex (p : Price n) (i : Color (Fin n)) :
    ∃ j, scan (representativeAt p (p i)) = Option.some (0,j) ∧ p (untag j) = p i := by
  obtain ⟨v,hv,_⟩ := scan_le (f:=representativeAt p (p i)) (i:=tag i) (z:=(0,tag i))
    (by simp [representativeAt])
  obtain ⟨j,hj⟩ := scan_mem hv
  unfold representativeAt at hj
  split at hj
  · rename_i hh
    cases hj; exact ⟨j,hv,hh⟩
  · contradiction

theorem agree (p : Price n) (i : Color (Fin n)) : p (untag (vertex p i)) = p i := by
  obtain ⟨j,hj,he⟩ := has_vertex p i
  rw [vertex,hj]; exact he

theorem flat_vertex (p : Price n) (x : Wt (n+n)) : Flat p (x ∘ vertex p) := by
  intro i j he
  obtain ⟨a,ha,_⟩ := has_vertex p i
  simp only [comp_apply,vertex,← he,ha,Option.getD_some]

def endpoints (v : Color (Fin n) → Fin (n+n)) : Ball.Graph (n+n) n :=
  fun i => (v (i,false),v (i,true))

theorem misses_eq (v : Color (Fin n) → Fin (n+n)) (w : Wt n) (x : Wt (n+n)) (d : ℝ) :
    Ball.misses (endpoints v) w x d = outliers (w-diff (x ∘ v)) d := rfl

theorem vertex_read (hu : Flat p u) : (u ∘ untag) ∘ vertex p = u :=
  funext fun i => hu _ _ (agree p i)

abbrev Fit (n : ℕ) := Price n × ℝ

def Hard (p : Price n) (w : Wt n) (b : ℕ) (d : ℝ) :=
  ∀ u, Flat p u → b < (outliers (w-diff u) d).card

structure Fits (p : Price n) (w : Wt n) (b J : ℕ) (v : Fit n) : Prop where
  plain : Flat p v.1
  nonneg : 0 ≤ v.2
  exceptions : (outliers (w-diff v.1) v.2).card ≤ b*Ball.quota J
  small : ∀ {A : ℝ}, 0 ≤ A → (∀ e, |w e| ≤ A) → ∀ i, |v.1 i| ≤ (2*n)*A
  hard : 0 < v.2 → Hard p w b (v.2 / Ball.factor (n+n))

theorem encode {y : Ball.Result (n+n)}
    (hy : Ball.Quantile (endpoints (vertex p)) w b J y) :
    Fits p w b J (y.1 ∘ vertex p,y.2) := by
  refine ⟨flat_vertex p y.1,hy.nonneg,hy.mass,?_,?_⟩
  · intro A ha hw i
    simpa only [comp_apply,Nat.cast_add,two_mul] using hy.bounded ha hw (vertex p i)
  · intro hd u hu
    have hx := hy.lower hd (u ∘ untag)
    rw [misses_eq,vertex_read hu] at hx
    exact hx

def vertexCode : Build K (@vertex n) (8000*(n+1)^2) := by
  apply Build.limit
  · unfold vertex
    apply colorTable
    apply proj₂; apply getD
    · apply scanCode
      unfold representativeAt; chrom
    · chrom
  · norm_num; ring_nf; omega

def endpointsCode : Build K (@endpoints n) (250*(n+1)) := by
  apply Build.limit
  · unfold endpoints
    apply table; chrom
  · ring_nf; omega

def paintBack : Build K (fun z : (Color (Fin n) → Fin (n+n)) × Ball.Result (n+n) =>
    (z.2.1 ∘ z.1,z.2.2)) (300*(n+1)) := by
  apply Build.limit
  · apply pair
    · apply colorTable
      simp only [comp_apply]; chrom
    · chrom
  · ring_nf; omega

def graphTime (n b J : ℕ) := 10000000000*(n^2+(b+1)*n*(J+1)^2)

structure Fitter (K : Type) [Field K] [DecidableEq K] (n b J : ℕ) where
  fit : Price n → Wt n → Fit n
  code : Build K (fun z : Price n × Wt n => fit z.1 z.2) (graphTime n b J)
  spec : ∀ p w, Fits p w b J (fit p w)

def compileFit {a : ℕ} {g : Ball.Graph (n+n) n → Wt n → Ball.Result (n+n)}
    (B : Build K (fun z : Ball.Graph (n+n) n × Wt n => g z.1 z.2) a)
    (hg : ∀ G w, Ball.Quantile G w b J (g G w))
    (ha : 10000*(n+1)^2+a ≤ graphTime n b J) : Fitter K n b J where
  fit p w := let v := vertex p; let z := g (endpoints v) w; (z.1 ∘ v,z.2)
  spec _ _ := encode (hg _ _)
  code := by
    apply Build.limit
    · let q := atom (.snd (X:=Price n × Wt n) (Y:=Color (Fin n) → Fin (n+n))) (K:=K)
      exact share (f:=fun z : Price n × Wt n => vertex z.1)
        (g:=fun z v => ((g (endpoints v) z.2).1 ∘ v,(g (endpoints v) z.2).2))
        ((atom .fst).seq vertexCode) ((pair q
        ((pair (q.seq endpointsCode) (atom .fst).proj₂).seq B)).seq paintBack)
    · ring_nf at ha ⊢; omega

def fitter (hn : 0 < n) (hb : b ≤ 2*n) (hj : n+n+n ≤ 2^J) (hp : 0 < J) : Fitter K n b J := by
  have he : n+1 ≤ 2*n := by omega
  have hh := Nat.pow_le_pow_left he 2
  by_cases ht : b = 0
  · subst b
    let P : Ball.Engine K (n+n) n J := Ball.engine J (by omega) hn (by omega) (by omega)
    apply compileFit (g:=Ball.tree P ⟨0,hn⟩) (Ball.treeCode P ⟨0,hn⟩) (fun _ _ => Ball.tree_ok P _)
    have ht := Nat.mul_le_mul he he
    have hx := Nat.mul_le_mul (show n+n+n+1 ≤ 4*n by omega) (Nat.le_self_pow (by decide : 2≠0) (J+1))
    have hh' := Nat.mul_le_mul (show n+n+1 ≤ 3*n by omega) he
    unfold graphTime; ring_nf at *; omega
  · have hs : Ball.Sizes (n+n) n b J := ⟨hn,by omega,by omega,hj,hp⟩
    let F : Ball.Device K (n+n) n b J := Ball.device (by omega) hs
    apply compileFit (g:=F.out) F.code F.spec
    have hx := Ball.linear hs hb
    unfold graphTime; ring_nf at hx hh ⊢; omega

end WLMI.Flag
end

/-!
# Paying for a split by the changes of endpoint classes

Every endpoint that ceases to belong to a strict majority child loses
at least one unit of logarithmic potential. All choices of a strict
majority are used only in the proof of the bound.
-/
noncomputable section
namespace WLMI.Flag
open Finset
variable {n b J : ℕ} {p q v z : Price n} {w : Wt n} {d D : ℝ}
  {i j : Color (Fin n)}

def cell (p : Price n) (i : Color (Fin n)) :=
  univ.filter fun e => p e = p i

theorem cell_mem (p : Price n) (i) : i ∈ cell p i := by simp [cell]
theorem cell_pos (p : Price n) (i) : 0 < (cell p i).card := card_pos.mpr ⟨_,cell_mem p i⟩
theorem smaller (h : Flat q p) (i) : cell q i ⊆ cell p i := by
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,h e i (mem_filter.mp he).2⟩

def logCell (p : Price n) (i : Color (Fin n)) := Nat.clog 2 (cell p i).card
def potential (p : Price n) := ∑ i, logCell p i

theorem potential_le (p : Price n) (hj : n+n ≤ 2^J) : potential p ≤ 2*n*J := by
  have he : Fintype.card (Color (Fin n)) = 2*n := by simp [Color,mul_comm]
  apply le_trans (sum_le_card_nsmul _ _ J ?_)
  · rw [card_univ,he,smul_eq_mul]
  · intro i _
    apply Nat.clog_le_of_le_pow
    exact (card_le_univ _).trans (by rw [he]; omega)

theorem log_mono (h : Flat q p) (i) : logCell q i ≤ logCell p i :=
  Nat.clog_mono_right _ (card_le_card (smaller h i))

theorem potential_mono (h : Flat q p) : potential q ≤ potential p :=
  sum_le_sum fun i _ => log_mono h i

def major (p q : Price n) (i) := (cell p i).card < 2*(cell q i).card

theorem log_drop (h : ¬major p q i) : logCell q i + 1 ≤ logCell p i := by
  have hh := Nat.le_of_not_lt h
  have hi := cell_pos q i
  have he : Nat.clog 2 (2*(cell q i).card) = logCell q i + 1 := by
    rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega)]
    rw [show (2*(cell q i).card + 2 - 1)/2 = (cell q i).card by omega]
    rfl
  rw [← he]
  exact Nat.clog_mono_right _ hh

theorem major_same (h : Flat q p) (hi : major p q i) (hj : major p q j)
    (he : p i = p j) : q i = q j := by
  have hc : cell p i = cell p j := by simp only [cell,he]
  by_contra hn
  have hdis : Disjoint (cell q i) (cell q j) := disjoint_left.mpr fun _ a b =>
    hn ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have hu := card_le_card (union_subset ((smaller h i).trans hc.subset) (smaller h j))
  rw [card_union_of_disjoint hdis] at hu
  unfold major at hi hj; rw [hc] at hi; omega

open scoped Classical in
def pullOn (p q v : Price n) (x : ℝ) :=
  if h : ∃ j, p j = x ∧ major p q j then v h.choose else 0

def pullBack (p q v : Price n) : Price n := pullOn p q v ∘ p

theorem pull_flat (p q v : Price n) : Flat p (pullBack p q v) := by
  intro i j he
  exact congrArg (pullOn p q v) he

theorem pull_same (h : Flat q p) (hv : Flat q v) (hi : major p q i) :
    pullBack p q v i = v i := by
  have hh : ∃ j, p j = p i ∧ major p q j := ⟨i,rfl,hi⟩
  change pullOn p q v (p i) = _
  rw [pullOn,dite_eq_left hh]
  exact hv _ _ (major_same h hh.choose_spec.2 hi hh.choose_spec.1)

theorem pay (h : Flat q p) (hv : Flat q v) (he : Close w v d) (hd : d ≤ D) :
    (outliers (w - diff (pullBack p q v)) D).card + potential q ≤ potential p := by
  let a := w-diff (pullBack p q v)
  have hp (i : Fin n) : (if D < |a i| then 1 else 0) +
      (logCell q (i,false)+logCell q (i,true)) ≤ logCell p (i,false)+logCell p (i,true) := by
    have h₁ := log_mono h (i,false)
    have h₂ := log_mono h (i,true)
    split
    · rename_i hx
      by_cases h₀ : major p q (i,false)
      · by_cases h₃ : major p q (i,true)
        · simp only [a,Pi.sub_apply,diff,pull_same h hv h₀,pull_same h hv h₃] at hx
          exact False.elim (hx.not_ge ((he i).trans hd))
        · have := log_drop h₃; omega
      · have := log_drop h₀; omega
    · omega
  have hs := sum_le_sum (s:=univ) (fun i _ => hp i)
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at hs
  unfold potential Color
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,add_comm (logCell _ (_,true))]
  exact hs

theorem Hard.progress (hs : Hard p w b D) (h : Flat q p) (hv : Flat q v)
    (he : Close w v d) (hd : d ≤ D) : potential q + b < potential p := by
  have := hs _ (pull_flat p q v)
  have := pay h hv he hd
  omega

theorem Hard.pull (hs : Hard p (w-diff z) b D) (hz : Flat p z) : Hard p w b D := by
  intro v hv
  have hc : Flat p (v-z) := fun i j hij => by simp [hv i j hij,hz i j hij]
  have he : w-diff z-diff (v-z) = w-diff v := by
    funext e; simp only [Pi.sub_apply,diff]; ring
  rw [← he]
  exact hs _ hc

theorem lex_pre (p q : Price n) : Flat (lex p q) p :=
  fun _ _ h => ((lex_order p q).same.mp h).1

theorem Flat.trans (h : Flat p q) (k : Flat q v) : Flat p v :=
  fun i j he => k i j (h i j he)

end WLMI.Flag
end

/-!
# Choosing the scale by doubling the exception budget

The current radius is divided by the same power of two on each failure.
The cost of trying an unsuccessful precision is only a graph computation.
No field-valued subproblem is solved until the scale has been fixed.
-/
noncomputable section
namespace WLMI.Flag
open Function Model Layer
variable {K : Type} [Field K] [DecidableEq K]
  {n k J b j D g H : ℕ} {p q z u : Price n} {w : Wt n} {τ ρ F A : ℝ}

abbrev Families (K : Type) [Field K] [DecidableEq K] (n J : ℕ) :=
  ∀ b, b ≤ n → Fitter K n b J
abbrev Plot (n : ℕ) := Price n × Price n × Wt n × ℝ × ℝ
abbrev Target (n : ℕ) := Bool × Price n × ℝ

def halt (z : Price n) (τ : ℝ) : Target n := (true,z,τ)
def choose (z u : Price n) (ρ : ℝ) : Target n := (false,z+u,ρ)
def direct (z : Price n) (ρ : ℝ) : Target n := (false,z,ρ)
def lowerScale (D : ℕ) (ρ : ℝ) := ρ/2^D

def atLimit (D : ℕ) (x : Plot n) :=
  let σ := lowerScale D x.2.2.2.2
  if σ ≤ x.2.2.2.1 then halt x.2.1 x.2.2.2.1 else direct x.2.1 σ

def questionAt (f : Fitter K n b J) (x : Plot n) := f.fit x.1 (x.2.2.1 - diff x.2.1)

def tryNext (D : ℕ) (x : Plot n) : Plot n :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,lowerScale D x.2.2.2.2)

def withFit (D : ℕ) (f : Fitter K n b J) (go : Plot n → Target n) (x : Plot n) :=
  let σ := lowerScale D x.2.2.2.2
  if σ ≤ x.2.2.2.1 then halt x.2.1 x.2.2.2.1
  else
    let y := questionAt f x
    if y.2 ≤ σ then choose x.2.1 y.1 σ else go (tryNext D x)

def plan (D : ℕ) (f : Families K n J) : ℕ → ℕ → Plot n → Target n
  | 0, _ => atLimit D
  | j+1, b => if h : b < n then withFit D (f b h.le) (plan D f j (2*b)) else atLimit D

/-- Lower bound on the progress of *any* refinement at the requested precision. -/
def Force (p : Price n) (w : Wt n) (F ρ : ℝ) (k H b : ℕ) :=
  ∀ q u, Flat q p → Flat q u → Close w u (F*ρ) →
    potential q + k+1 ≤ H ∧ 2*potential q + b ≤ 2*H

structure GoalScale (p : Price n) (w : Wt n) (F τ : ℝ) (k H J g : ℕ)
    (y : Target n) : Prop where
  plain : Flat p y.2.1
  full : Within (2^g*y.2.2) (w - diff y.2.1)
  finish : y.1 = true → y.2.2 = τ
  step : y.1 = false → τ < y.2.2 ∧ ∀ q u, Flat q p → Flat q u → Close w u (F*y.2.2) →
    potential q+k+1 ≤ H ∧
      (outliers (w-diff y.2.1) y.2.2).card ≤ 2*Ball.quota J*(H-potential q)

structure Options (n D J : ℕ) (F : ℝ) : Prop where
  margin : 0 ≤ F
  factor : Ball.factor (n+n)*F ≤ 2^D
  J : 0 < J

structure Ready (p z : Price n) (w : Wt n) (τ ρ F : ℝ) (D k b j J H g : ℕ) : Prop where
  options : Options n D J F
  tolerance : 0 ≤ τ
  correction : Flat p z
  pos : 0 ≤ ρ
  budget : k+1 ≤ b
  length : n ≤ b*2^j
  credit : potential p ≤ H
  magnitude : ∀ i, (4*n+1)*|w i-diff z i| *2^(D*(j+1)) ≤ 2^g*ρ
  progress : τ < lowerScale D ρ → Force p w F (lowerScale D ρ) k H b

variable {v : Fit n}

theorem lower_ok (opt : Options n D J F) (hr : 0 ≤ ρ) :
    F * lowerScale D ρ ≤ ρ / Ball.factor (n+n) := by
  have hd : 0 < Ball.factor (n+n) := by unfold Ball.factor; positivity
  apply (le_div_iff₀ hd).mpr
  unfold lowerScale
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^D)).mpr
  linarith only [mul_le_mul_of_nonneg_right opt.factor hr]

theorem Ready.next (h : Ready p z w τ ρ F D k b (j+1) J H g)
    (hv : Fits p (w-diff z) b J v) (hf : lowerScale D ρ < v.2) :
    Ready p z w τ (lowerScale D ρ) F D k (2*b) j J H g := by
  have hm := h.pos
  have hs : 0 ≤ lowerScale D ρ := div_nonneg hm (by positivity)
  refine ⟨h.options,h.tolerance,h.correction,hs,by have := h.budget; omega,?_,
    h.credit,?_,?_⟩
  · have := h.length
    rw [pow_succ] at this
    exact this.trans_eq (by ring)
  · intro i
    rw [lowerScale,← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<2^D),mul_assoc,
      ← pow_add,← Nat.mul_succ]
    exact h.magnitude i
  · intro _ q v' hq hu hc
    have hw := (hv.hard (hs.trans_lt hf)).pull h.correction
    have hp := hw.progress hq hu hc ((lower_ok h.options hs).trans
      (div_le_div_of_nonneg_right hf.le (by unfold Ball.factor; positivity)))
    have := h.credit
    have := h.budget
    omega

theorem Ready.scale (h : Ready p z w τ ρ F D k b j J H g) (i : Fin n) :
    (4*n+1)*|w i-diff z i| ≤ 2^g*lowerScale D ρ := by
  have hm : D ≤ D*(j+1) := Nat.le_mul_of_pos_right D (by omega)
  rw [lowerScale,← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<2^D)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hm)
    (by positivity)).trans (h.magnitude i)

theorem Ready.small (h : Ready p z w τ ρ F D k b j J H g) (hs : lowerScale D ρ ≤ τ) :
    GoalScale p w F τ k H J g (halt z τ) := by
  refine ⟨h.correction,?_,fun _ => rfl,fun h' => by contradiction⟩
  intro i
  apply abs_le.mp
  calc
    _ ≤ (4*n+1)*|w i-diff z i| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    _ ≤ 2^g*lowerScale D ρ := h.scale i
    _ ≤ 2^g*τ := by gcongr

theorem Ready.chosen (h : Ready p z w τ ρ F D k b j J H g) (hs : τ < lowerScale D ρ)
    (hp : Flat p u) (hw : Within (2^g*lowerScale D ρ) (w-diff u))
    (hc : (outliers (w-diff u) (lowerScale D ρ)).card ≤ b*Ball.quota J) :
    GoalScale p w F τ k H J g (direct u (lowerScale D ρ)) := by
  refine ⟨hp,hw,fun he => by contradiction,fun _ => ⟨hs,?_⟩⟩
  intro q v' hq hv hd
  obtain ⟨h₁,h₂⟩ := h.progress hs q v' hq hv hd
  refine ⟨h₁,hc.trans ?_⟩
  have hb : b ≤ 2*(H-potential q) := by omega
  exact (Nat.mul_le_mul_right _ hb).trans_eq (by ring)

theorem Ready.endHere (h : Ready p z w τ ρ F D k b j J H g) (hb : n ≤ b) :
    GoalScale p w F τ k H J g (atLimit D (p,z,w,τ,ρ)) := by
  simp only [atLimit]
  split
  · exact h.small (by assumption)
  · rename_i hs
    apply h.chosen (lt_of_not_ge hs) h.correction
    · intro i
      exact abs_le.mp (le_trans (le_mul_of_one_le_left (abs_nonneg _) (by
        change (1:ℝ) ≤ 4*n+1; linarith)) (h.scale i))
    · have hq : 0 < Ball.quota J := Nat.mul_pos (by decide) h.options.J
      exact (Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans
        (hb.trans (Nat.le_mul_of_pos_right _ hq)))

theorem residual_eq (w : Wt n) (z u : Price n) :
    w-diff (z+u) = (w-diff z)-diff u := by rw [diff_sum]; abel

theorem threshold_mono (w : Wt n) {x y : ℝ} (h : x ≤ y) :
    (outliers w y).card ≤ (outliers w x).card :=
  Finset.card_le_card fun _ hi => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,h.trans_lt (Finset.mem_filter.mp hi).2⟩

theorem Ready.accept (h : Ready p z w τ ρ F D k b j J H g) (hs : τ < lowerScale D ρ)
    (hv : Fits p (w-diff z) b J v) (he : v.2 ≤ lowerScale D ρ) :
    GoalScale p w F τ k H J g (choose z v.1 (lowerScale D ρ)) := by
  apply h.chosen hs (fun i j hij => show (z+v.1) i = (z+v.1) j by
    simp only [Pi.add_apply,h.correction i j hij,hv.plain i j hij])
  · let U := 2^g*lowerScale D ρ
    have hp : 0 < (4*n+1:ℝ) := by positivity
    let C := U/(4*n+1)
    have hc : 0 ≤ C :=
      div_nonneg (mul_nonneg (by positivity) (h.tolerance.trans hs.le)) hp.le
    have hb (i) : |(w-diff z) i| ≤ C := (le_div_iff₀ hp).mpr (by
      rw [mul_comm]; exact h.scale _)
    have hm := hv.small hc hb
    have hu : C*(4*n+1) = U := div_mul_cancel₀ _ hp.ne'
    rw [residual_eq]
    intro i
    have h₀ := abs_le.mp (hb i)
    have h₁ := abs_le.mp (hm (i,true))
    have h₂ := abs_le.mp (hm (i,false))
    change -U ≤ (w-diff z) i - (v.1 (i,true) - v.1 (i,false)) ∧
      (w-diff z) i - (v.1 (i,true) - v.1 (i,false)) ≤ U
    constructor <;> linarith only [h₀,h₁,h₂,hu]
  · rw [residual_eq]
    exact (threshold_mono _ he).trans hv.exceptions

theorem plan_ok (f : Families K n J) (h : Ready p z w τ ρ F D k b j J H g) :
    GoalScale p w F τ k H J g (plan D f j b (p,z,w,τ,ρ)) := by
  induction j generalizing b ρ with
  | zero =>
    rw [plan]
    exact h.endHere (by simpa using h.length)
  | succ j ih =>
    rw [plan]
    split
    · rename_i hb
      have hs := (f b hb.le).spec p (w - diff z)
      simp only [withFit,questionAt]
      split
      · exact h.small (by assumption)
      · rename_i ht
        by_cases hv : ((f b hb.le).fit p (w - diff z)).2 ≤ lowerScale D ρ
        · simp only [hv,ite_true]; exact h.accept (lt_of_not_ge ht) hs hv
        · simp only [hv,ite_false]; exact ih (h.next hs (lt_of_not_ge hv))
    · rename_i hb
      exact h.endHere (le_of_not_gt hb)

end WLMI.Flag
end
