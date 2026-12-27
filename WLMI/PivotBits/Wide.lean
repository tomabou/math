import WLMI.PivotBits.Affine
import WLMI.Blocking.PanelJournal

/-!
# The wide search buffer

We work with the actual Panel coordinates. A height invariant for X,Y,U,V
is obtained before bounding P,Q. No hypothesis on the correctness of the
search, dominance of prices, or order of pivot rows appears here.
-/
noncomputable section
namespace WLMI.PivotBits.Wide
open Matrix Height Panel Finset
variable {K : Type} [Field K] {n d k s b a m : ℕ} {g : Gauge K}
    {w : Base K n d} {B : Pack K n d k}
    {t : Fin k} {i : Fin n} {e : Fin (n+n)}

def dict (B : Pack K n d k) := Matrix.of (Panel.value B)

inductive BaseCells (w : Base K n d) : K → Prop
  | x (u j) : BaseCells w (w.X u j)
  | y (f j) : BaseCells w (w.Y f j)

inductive Factors (B : Pack K n d k) : K → Prop
  | x (u j) : Factors B (B.1.X u j)
  | y (f j) : Factors B (B.1.Y f j)
  | u (j r) : Factors B (U B j r)
  | v (f r) : Factors B (V B f r)

inductive Records (B : Pack K n d k) : K → Prop
  | p (u j) : Records B (B.2.P u j)
  | q (u j) : Records B (B.2.Q u j)

theorem factors_gate (h : Panel.Fresh B.2 t) (he : ∀ u, B.1.1 u ≠ some e)
    (i : Fin n) (v : ℕ) :
    ∀ x, Factors (Panel.push B t i e v) x →
      Gate (Factors B) (PivotCoeffs (dict B) i e) 3 x := by
  let C := PivotCoeffs (dict B) i e
  have hc (u f) : C (Panel.value B u f) := .inl ⟨u,f,rfl⟩
  have hi : C (Panel.value B i e)⁻¹ := .inr rfl
  intro x hx
  cases hx with
  | x u j => exact (Gate.read (.x u j)).mono (by decide)
  | y f j => exact (Gate.read (.y f j)).mono (by decide)
  | u j r =>
    by_cases hr : r = t
    · subst r; rw [Panel.newU h he,sub_eq_add_neg]
      exact ((Gate.indicator (j=i)).pad.add (Gate.param (hc j e)).neg).mul hi
    · rw [Panel.keepU h _ hr]
      exact (Gate.read (.u j r)).mono (by decide)
  | v f r =>
    by_cases hr : r = t
    · subst r; rw [Panel.newV h]
      exact (Gate.param (hc i f)).mono (by decide)
    · rw [Panel.keepV h _ hr]
      exact (Gate.read (.v f r)).mono (by decide)

/-- Apply the affine height bound to each actual coordinate of the buffer. -/
theorem records_gate (B : Pack K n d k) (t : Fin k) (i : Fin n) (e : Fin (n+n)) (v : ℕ) :
    ∀ x, Records (Panel.push B t i e v) x →
      Gate (Records B) (fun y => Factors B y ∨ PivotCoeffs (dict B) i e y) (k+3) x := by
  let S := Records B
  let C := fun y => Factors B y ∨ PivotCoeffs (dict B) i e y
  have hi : C (Panel.value B i e)⁻¹ := .inr (.inr rfl)
  have hm (j : Fin (d+k)) : Gate S C (k+1) (mix B.2.P (V B e) j) := by
    have h : ∀ r ∈ (univ : Finset (Fin k)), Gate S C 1 (V B e r * B.2.P r j) :=
      fun r _ => (Gate.read (.p r j)).mul (.inl (.v e r))
    simpa only [Panel.mix,card_univ,Fintype.card_fin,Nat.add_comm 1] using Gate.sum _ h
  have hn (j : Fin (d+k)) : Gate S C (k+1) (mix B.2.Q (U B i) j) := by
    have h : ∀ r ∈ (univ : Finset (Fin k)), Gate S C 1 (U B i r * B.2.Q r j) :=
      fun r _ => (Gate.read (.q r j)).mul (.inl (.u i r))
    simpa only [Panel.mix,card_univ,Fintype.card_fin,Nat.add_comm 1] using Gate.sum _ h
  have hl (j : Fin (d+k)) : Gate S C 1 (Half.join (-(B.1.Y e)) (unitCol t) j) := by
    obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective j
    · simp only [finSumFinEquiv_apply_left,Half.joinL,Pi.neg_apply]
      exact (Gate.param (.inl (.y e j))).neg
    · simp only [finSumFinEquiv_apply_right,Half.joinR]
      exact (Gate.indicator (j=t)).pad
  have hr (j : Fin (d+k)) : Gate S C 1 (Half.join (B.1.X i) (unitCol t) j) := by
    obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective j
    · simp only [finSumFinEquiv_apply_left,Half.joinL]
      exact Gate.param (.inl (.x i j))
    · simp only [finSumFinEquiv_apply_right,Half.joinR]
      exact (Gate.indicator (j=t)).pad
  intro x hx
  cases hx with
  | p u j =>
    change Gate S C _ (Function.update B.2.P t ((Panel.value B i e)⁻¹ • column B t e) u j)
    by_cases hu : u = t
    · subst u
      rw [Function.update_self,Pi.smul_apply,smul_eq_mul,column,Pi.sub_apply,sub_eq_add_neg]
      exact (((hl j).mono (by omega)).add (hm j).neg).mul hi
    · rw [Function.update_of_ne hu]; exact (Gate.read (.p u j)).mono (Nat.zero_le _)
  | q u j =>
    change Gate S C _ (Function.update B.2.Q t (Panel.row B t i) u j)
    by_cases hu : u = t
    · subst u
      rw [Function.update_self,Panel.row,Pi.add_apply]
      exact (((hr j).mono (by omega)).add (hn j)).pad
    · rw [Function.update_of_ne hu]; exact (Gate.read (.q u j)).mono (Nat.zero_le _)

theorem has_zero (S C : K → Prop) (j : ℕ) : Gate S C j (0:K) :=
  Gate.zero.mono (Nat.zero_le _)

theorem extended {S C : K → Prop} {X : Delay.Vec K d} {Y : Delay.Vec K m}
    (hx : ∀ j, Gate S C 0 (X j)) (hy : ∀ j, Gate S C 0 (Y j)) (s : ℕ) :
    ∀ j, Gate S C 1 (Panel.extend X s Y j) := by
  intro j
  apply (hx j).add
  unfold Panel.embed
  split
  · cases MM.inside m (j.val-s) with
    | none => exact Gate.zero
    | some r => exact hy r
  · exact Gate.zero

theorem save_gate (B : Pack K n d k) (s : ℕ) :
    ∀ x, BaseCells (Panel.save B s) x → Gate (Factors B) (fun _ => False) 1 x := by
  intro x hx
  cases hx with
  | x u j =>
    refine extended (X:=B.1.X u) (Y:=Half.join (U B u) (Panel.select B.2.rows u))
      (fun f => .read (.x u f)) ?_ s j
    intro f
    obtain ⟨f|f,rfl⟩ := finSumFinEquiv.surjective f
    · rw [finSumFinEquiv_apply_left,Half.joinL]; exact .read (.u u f)
    · rw [finSumFinEquiv_apply_right,Half.joinR]; exact Gate.indicator _
  | y f j =>
    refine extended (X:=B.1.Y f) (Y:=Half.join (V B f) (Panel.sparse B.1.1 B.2.rows f))
      (fun p => .read (.y f p)) ?_ s j
    intro p
    obtain ⟨p|p,rfl⟩ := finSumFinEquiv.surjective p
    · rw [finSumFinEquiv_apply_left,Half.joinL]; exact .read (.v f p)
    · rw [finSumFinEquiv_apply_right,Half.joinR]; exact Gate.indicator _

theorem empty_eval (w : Base K n d) (i : Fin n) (e : Fin (n+n)) :
    Panel.value (Panel.empty k w) i e = Far.spike w.1 i e + w.X i ⬝ᵥ w.Y e := by
  have hu : U (Panel.empty k w) i = 0 := funext fun t =>
    by simp [U,dots,Panel.empty,Box.P]
  rw [Panel.value,hu,zero_dotProduct,add_zero]; rfl

theorem save_eval (hs : Panel.Space B.1 s) (hd : s+(k+k) ≤ d) :
    dict (Panel.empty k (Panel.save B s)) = dict B := by
  ext i e
  rw [dict,Matrix.of_apply,empty_eval,dict,Matrix.of_apply,Panel.value]
  unfold Panel.save Panel.combine
  dsimp only
  rw [extend_dot hd (hs.1 i) (hs.2 e), Half.join_dot, ← spike_split B.2.rows B.1 i e]
  ring

theorem empty_factors (hb : Joint g (BaseCells w) b) :
    Joint g (Factors (Panel.empty k w)) b := by
  obtain ⟨D,hD,hD',hx⟩ := hb
  refine ⟨D,hD,hD',?_⟩
  intro x h
  cases h with
  | x u j => exact hx _ (.x u j)
  | y f j => exact hx _ (.y f j)
  | u j r => simp [U,dots,Panel.empty,Box.P]; exact g.zero _
  | v f r => simp [V,dots,Panel.empty,Box.Q]; exact g.zero _

theorem empty_records (g : Gauge K) (w : Base K n d) :
    Joint g (Records (Panel.empty k w)) 0 := by
  refine ⟨1,one_ne_zero,g.one,?_⟩
  intro x h
  cases h <;> change g.short 0 (1*0) <;> rw [mul_zero] <;> exact g.zero _

theorem empty_table (hb : Joint g (BaseCells w) b) :
    Table g (dict (Panel.empty k w)) (b+b+g.loss+d+1) := by
  obtain ⟨D,hD,hD',hx⟩ := hb
  have hD₂ := g.times hD' hD'
  refine ⟨D*D,mul_ne_zero hD hD,g.mono (by omega) hD₂,?_⟩
  intro i e
  rw [dict,Matrix.of_apply,empty_eval,mul_add]
  apply g.plus
  · rw [Far.spike]
    split
    · rw [mul_one]; exact g.mono (by omega) hD₂
    · rw [mul_zero]; exact g.zero _
  · rw [dotProduct,mul_sum]
    have hc : b+b+g.loss+d = b+b+g.loss+(univ : Finset (Fin d)).card := by simp
    rw [hc]
    apply g.sum_bound
    intro j _
    rw [mul_mul_mul_comm]
    exact g.times (hx _ (.x i j)) (hx _ (.y e j))

/-- The guards consist only of structural bounds, zero tests and the
absence of a sparse entry in the proposed pivot column. -/
inductive Steps (w : Base K n d) (k : ℕ) : Pack K n d k → ℕ → Prop
  | start : Steps w k (Panel.empty k w) 0
  | push {B : Pack K n d k} {m} (prev : Steps w k B m)
      {t i e} (free : Panel.Fresh B.2 t) (absent : ∀ u, B.1.1 u ≠ some e)
      (nz : Panel.value B i e ≠ 0) (v : ℕ) : Steps w k (Panel.push B t i e v) (m+1)
  | save {B : Pack K n d k} {m s} (prev : Steps w k B m)
      (space : Panel.Space B.1 s) (room : s+(k+k) ≤ d) :
      Steps w k (Panel.empty k (Panel.save B s)) (m+1)

theorem Steps.trace (h : Steps w k B m) :
    Trace (dict (Panel.empty k w)) (dict B) := by
  induction h with
  | start => exact .start
  | push prev hf he hn v ih =>
    unfold dict; rw [value_ok hf he hn]
    exact ih.pivot _ _ hn
  | save prev hs hd ih => rw [save_eval hs hd]; exact ih

def chartCost (g : Gauge K) (n d b : ℕ) := budget g n (b+b+g.loss+d+1)
def poolCost (g : Gauge K) (a : ℕ) := a+a+g.loss
def stepCost (g : Gauge K) (a : ℕ) := 3*(poolCost g a + g.loss + 1)

theorem Steps.table (h : Steps w k B m) (hb : Joint g (BaseCells w) b) :
    Table g (dict B) (chartCost g n d b) := by
  simpa only [Fintype.card_fin,chartCost] using h.trace.bound (empty_table hb)

/-- The two tall arrays grow only through append operations. -/
theorem Steps.factors (h : Steps w k B m) (hb : Joint g (BaseCells w) b) :
    Joint g (Factors B) (b+m*stepCost g (chartCost g n d b)) := by
  induction h with
  | start => rw [zero_mul,add_zero]; exact empty_factors hb
  | @push B m prev t i e hf he hn v ih =>
    rw [Nat.succ_mul, ← add_assoc]
    exact ih.advance (pivotCoeffs (prev.table hb) i e) (factors_gate hf he i v)
  | @save B m s prev hs hd ih =>
    have hh : Joint g (fun _ => False) 0 := ⟨1,one_ne_zero,g.one,fun _ hx => hx.elim⟩
    have hx := empty_factors (k:=k) (ih.advance hh (save_gate B s))
    apply hx.mono
    rw [Nat.succ_mul m]
    unfold stepCost
    omega

def recordRate (g : Gauge K) (k a b p : ℕ) :=
  (k+3) * ((b+p*stepCost g a+poolCost g a+g.loss)+g.loss+1)

/-- The logical rank-one factors have a smaller independent bound, so
the coefficients of the stored rows never depend on their own height. -/
theorem Steps.records (h : Steps w k B m) (hb : Joint g (BaseCells w) b)
    {p : ℕ} (hp : m ≤ p) :
    Joint g (Records B) (m * recordRate g k (chartCost g n d b) b p) := by
  induction h with
  | start => rw [zero_mul]; exact empty_records _ _
  | @push B m prev t i e hf he hn v ih =>
    rw [Nat.succ_mul m]
    have hm := prev.factors hb
    have hm' := hm.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.le_succ m) hp)) b)
    have hc := hm'.both (pivotCoeffs (prev.table hb) i e)
    exact (ih (by omega)).advance hc (records_gate B t i e v)
  | save => exact (empty_records ..).mono (Nat.zero_le _)

/-- Bit-height control for the entire saved and pending state on any
prefix of any guarded execution. The second bound is quadratic in m. -/
theorem run (h : Steps w k B m) (hb : Joint g (BaseCells w) b) :
    Joint g (Factors B) (b+m*stepCost g (chartCost g n d b)) ∧
    Joint g (Records B) (m * recordRate g k (chartCost g n d b) b m) ∧
    Table g (dict B) (chartCost g n d b) :=
  ⟨h.factors hb,h.records hb le_rfl,h.table hb⟩

end WLMI.PivotBits.Wide
