import WLMI.Weights.Signals

/-! # Multiplicative changes of auxiliary lengths and their growth bound -/
noncomputable section
namespace WLMI.Ball
open Finset Real
variable {m n J b k : ℕ} {u : Wt n} {s : Signal n}

def iterations (b J : ℕ) := 8*b*J
def radius (u : Wt n) (b : ℕ) := load u / (96*b)
def rate (u : Wt n) (b J : ℕ) := 4*J/radius u b
def quota (J : ℕ) := 1500*J

structure Sizes (m n b J : ℕ) : Prop where
  pos : 0 < n
  budget : 0 < b
  small : m ≤ 2*n
  log : m+n ≤ 2^J
  room : 0 < J

def ceiling (n b k : ℕ) := (n:ℝ) * exp (k / (32*b:ℝ))
structure Bounded (u : Wt n) (b k : ℕ) : Prop where
  lo : ∀ e, 1 ≤ u e
  mass : load u ≤ ceiling n b k

theorem two_exp (k : ℕ) : (2:ℝ)^k ≤ exp k := by
  rw [← mul_one (k:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) k

theorem exp_half (k : ℕ) : exp (k/2:ℝ) ≤ 2^k := by
  have hh : exp (1/2) ≤ 2 := by
    have hx := Real.add_one_le_exp (-(1/2))
    rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)] at hx
    norm_num at hx
    exact hx
  rw [div_eq_mul_inv,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by simpa using hh) k

theorem Bounded.nonneg (hu : Bounded u b k) (e) : 0 ≤ u e := zero_le_one.trans (hu.lo e)

theorem Bounded.min (hu : Bounded u b k) : (n:ℝ) ≤ load u := by
  simpa [load] using sum_le_sum (s:=univ) (fun e _ => hu.lo e)

theorem Bounded.start (n b : ℕ) : Bounded (fun _ : Fin n => (1:ℝ)) b 0 :=
  ⟨fun _ => le_rfl,by simp [ceiling,load]⟩

theorem ceiling_le (hs : Sizes m n b J) (hk : k ≤ iterations b J) :
    ceiling n b k ≤ exp (2*J) := by
  have ha : (n:ℝ) ≤ exp J := le_trans (b:=(2:ℝ)^J)
    (by exact_mod_cast (by have := hs.log; omega : n ≤ 2^J)) (two_exp J)
  have hb : (0:ℝ) < b := by exact_mod_cast hs.budget
  have hc : (k:ℝ) ≤ 8*b*J := by exact_mod_cast hk
  have hd : (k:ℝ) / (32*b) ≤ J := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold ceiling
  rw [two_mul,exp_add]
  exact mul_le_mul ha (exp_le_exp.mpr hd) (exp_pos _).le (exp_pos _).le

theorem length_cap (hs : Sizes m n b J) (hk : k ≤ iterations b J)
    (hu : Bounded u b k) {i : Fin n} {a : ℕ} (ha : 2^a ≤ u i) : a ≤ 4*J := by
  have hx : exp (a/2:ℝ) ≤ exp (2*J) :=
    (exp_half a).trans (ha.trans ((single_le_sum (s:=univ)
      (fun j _ => hu.nonneg j) (mem_univ i)).trans (hu.mass.trans (ceiling_le hs hk))))
  have := exp_le_exp.mp hx
  exact_mod_cast (by linarith : (a:ℝ) ≤ 4*J)

theorem Bounded.positive (hu : Bounded u b k) (hn : 0 < n) (hb : 0 < b) :
    0 < radius u b :=
  div_pos (lt_of_lt_of_le (by exact_mod_cast hn : (0:ℝ)<n) hu.min) (by positivity)

theorem Bounded.rate (hu : Bounded u b k) (hs : Sizes m n b J) (hk : k ≤ iterations b J) :
    Rate m u (radius u b) (rate u b J) := by
  have hh := hu.positive hs.pos hs.budget
  have hj : (0:ℝ) < J := by exact_mod_cast hs.room
  refine ⟨div_pos (by positivity) hh,hh.le,hu.nonneg,?_⟩
  rw [Ball.rate,div_mul_cancel₀ _ hh.ne']
  have hm : (m:ℝ) ≤ exp J := le_trans (b:=(2:ℝ)^J)
    (by exact_mod_cast (by have := hs.log; omega : m ≤ 2^J)) (two_exp J)
  have ha : (m:ℝ) ≤ exp (2*J) := hm.trans (exp_le_exp.mpr (by linarith))
  have hb : (2:ℝ) ≤ exp (2*J) := by
    have hj' : (1:ℝ) ≤ J := by exact_mod_cast hs.room
    linarith [Real.add_one_le_exp (2*J)]
  calc
    _ ≤ exp (2*J)+exp (2*J) := add_le_add ha (hu.mass.trans (ceiling_le hs hk))
    _ = 2*exp (2*J) := (two_mul _).symm
    _ ≤ exp (2*J)*exp (2*J) := by gcongr
    _ = exp (4*J) := by rw [← exp_add]; congr 1; ring

theorem Bounded.quota (hu : Bounded u b k) (hs : Sizes m n b J) :
    Ball.rate u b J * stock m u + (∑ e, u e)/radius u b ≤ ((b * quota J : ℕ):ℝ) := by
  have hp := hu.positive hs.pos hs.budget
  have hl : 0 < load u := lt_of_lt_of_le (by exact_mod_cast hs.pos : (0:ℝ)<n) hu.min
  have hz : (m:ℝ) ≤ 2*load u :=
    le_trans (b:=2*(n:ℝ)) (by exact_mod_cast hs.small) (by have := hu.min; linarith)
  have hb : (0:ℝ) < b := by exact_mod_cast hs.budget
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hs.room
  have he : load u / radius u b = 96*b := by rw [radius]; field_simp
  calc
    _ ≤ (4*J / radius u b)*(3*load u) + load u / radius u b :=
      add_le_add (mul_le_mul_of_nonneg_left (by unfold stock; change (m:ℝ)+load u ≤ _; linarith)
         (by positivity)) le_rfl
    _ = (12*J+1)*(load u / radius u b) := by ring
    _ ≤ _ := by rw [he]; unfold Ball.quota; push_cast; nlinarith

end WLMI.Ball
end

/-! # The multiplicative-weights argument for the residual quantile -/
noncomputable section
namespace WLMI.Ball
open Finset
variable {m n b J k : ℕ}
abbrev Result (m : ℕ) := Wt m × ℝ
abbrev Trial (m n : ℕ) := Result m × Mask n
abbrev Stage (m n : ℕ) := Wt n × Result m
abbrev Data (m n : ℕ) := Graph m n × Wt n × Neighbors m n

structure Upper (G : Graph m n) (w : Wt n) (b J : ℕ) (v : Result m) : Prop where
  nonneg : 0 ≤ v.2
  mass : (misses G w v.1 v.2).card ≤ b*quota J
  bounded : ∀ {A : ℝ}, 0 ≤ A → (∀ e, |w e| ≤ A) → ∀ i, |v.1 i| ≤ m*A

structure Hit (G : Graph m n) (w : Wt n) (b J : ℕ) (u : Wt n) (y : Trial m n) : Prop where
  answer : Upper G w b J y.1
  rise : load (weight u y.2) ≤ load u + 3*radius u b
  wake : 0 < y.1.2 → ∀ x, ∃ j, y.2 j = true ∧ j ∈ misses G w x (y.1.2 / factor m)

structure Quantile (G : Graph m n) (w : Wt n) (b J : ℕ) (v : Result m)
    : Prop extends Upper G w b J v where
  lower : 0 < v.2 → ∀ x, b < (misses G w x (v.2 / factor m)).card

structure Ledger (G : Graph m n) (w : Wt n) (b J k : ℕ) (s : Stage m n) : Prop where
  safe : Bounded s.1 b k
  answer : Upper G w b J s.2
  progress : ∃ a : Fin n → ℕ, (∀ i, 2^(a i) ≤ s.1 i) ∧
    ∀ x d, 0 < d → d ≤ s.2.2 → k ≤ ∑ i ∈ misses G w x (d / factor m), a i

variable {G : Graph m n} {w u : Wt n} {s : Stage m n} {y : Trial m n} {v : Result m}

def best (v v' : Result m) := if v.2 ≤ v'.2 then v else v'
def first (y : Trial m n) : Stage m n := (weight (fun _ => 1) y.2,y.1)
def more (s : Stage m n) (y : Trial m n) : Stage m n := (weight s.1 y.2,best s.2 y.1)

theorem hit_step (h : Hit G w b J u y) {d : ℝ} (hd : 0 < d) (hd' : d ≤ y.1.2)
    (x : Wt m) : 1 ≤ ∑ i ∈ misses G w x (d / factor m), if y.2 i then 1 else 0 := by
  obtain ⟨j,hj,hu⟩ := h.wake (hd.trans_le hd') x
  have ht : j ∈ misses G w x (d / factor m) := mem_filter.mpr ⟨mem_univ _,
    (div_le_div_of_nonneg_right hd' (by unfold factor; positivity)).trans_lt (mem_filter.mp hu).2⟩
  exact le_trans (by rw [ite_eq_left hj])
    (single_le_sum (f:=fun i => if y.2 i then (1:ℕ) else 0) (fun _ _ => Nat.zero_le _) ht)

theorem next (hu : Bounded u b k) (h : Hit G w b J u y) (hb : 0 < b) :
    Bounded (weight u y.2) b (k+1) := by
  refine ⟨fun e => (hu.lo e).trans ?_,h.rise.trans ?_⟩
  · unfold weight; split <;> linarith [hu.lo e]
  · unfold ceiling
    rw [Nat.cast_succ,add_div,Real.exp_add,← mul_assoc]
    have he : load u + 3*radius u b = load u * (1/(32*b)+1) := by
      unfold radius
      have hb' : (b:ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [he]
    exact mul_le_mul hu.mass (Real.add_one_le_exp _) (by positivity) (by positivity)

theorem up {a : Fin n → ℕ} {p : Mask n} (ha : ∀ i, 2^(a i) ≤ u i) (i : Fin n) :
    (2:ℝ)^(a i + if p i then 1 else 0) ≤ weight u p i := by
  have := ha i
  unfold weight
  cases p i <;> simp [pow_succ] <;> linarith

theorem Hit.first (h : Hit G w b J (fun _ => 1) y) (hb : 0 < b) :
    Ledger G w b J 1 (first y) := by
  refine ⟨next (Bounded.start ..) h hb,h.answer,fun i => if y.2 i then 1 else 0,?_,
    fun x d hd hd' => hit_step h hd hd' x⟩
  intro i
  simpa [Ball.first] using (up (p:=y.2) (a:=fun _ => 0) (u:=fun _ => 1) (by simp) i)

theorem Ledger.more (s₀ : Ledger G w b J k s) (h : Hit G w b J s.1 y) (hb : 0 < b) :
    Ledger G w b J (k+1) (more s y) := by
  obtain ⟨a,ha,ht⟩ := s₀.progress
  refine ⟨next s₀.safe h hb,?_,fun i => a i + if y.2 i then 1 else 0,up ha,?_⟩
  · simp only [Ball.more,best]
    split
    · exact s₀.answer
    · exact h.answer
  · intro x d hd hd'
    have hu : d ≤ min s.2.2 y.1.2 := by
      simp only [Ball.more,best] at hd'
      split at hd' <;> grind
    rw [sum_add_distrib]
    exact Nat.add_le_add (ht _ _ hd (le_min_iff.mp hu).1) (hit_step h hd (le_min_iff.mp hu).2 x)

theorem Ledger.done (hs : Sizes m n b J) (h : Ledger G w b J (iterations b J) s) :
    Quantile G w b J s.2 := by
  refine ⟨h.answer,?_⟩
  intro hd x
  by_contra! hx
  obtain ⟨a,ha,hq⟩ := h.progress
  have hu := (hq x _ hd le_rfl).trans (sum_le_card_nsmul _ a _
    (fun i _ => length_cap hs le_rfl h.safe (ha i)))
  rw [smul_eq_mul] at hu
  have hb := Nat.mul_le_mul_right (4*J) hx
  have hp := Nat.mul_pos hs.budget hs.room
  unfold iterations at hu
  ring_nf at hu hb; omega

end WLMI.Ball
end

/-!
# The actual quantile algorithm on a sparse list of pairs

Incidence lists are shared by all measurements. The only changes to edge
lengths are doublings on the selected closed walk.
-/
noncomputable section
namespace WLMI.Ball
open Finset
variable {K : Type} [Field K] [DecidableEq K] {m n b J k : ℕ}

abbrev Flags (K : Type) [Field K] [DecidableEq K] (n J : ℕ) :=
  Buffer.Store K Bool n (100*(J+1)*n) (100*(J+1))

variable (P : Engine K m n J) (B : Flags K n J) (i : Fin n)
  {G : Graph m n} {w u : Wt n} {f : Labels m n} {h R : ℝ}

abbrev Local (m n : ℕ) := Graph m n × Labels m n × Fin n × ℝ

def outcome (z : Local m n) : Trial m n :=
  ((coord z.2.1,z.2.2.2),seen B (m+1) (fire z.1 z.2.1 z.2.2.1 z.2.2.2))

def select (z : Info m n) (f : Labels m n) (h : ℝ) : Local m n :=
  let v := score z.1 z.2.1 z.2.2 f h
  let e := biggest i v
  (z.1,f,e,v e)

def sample (b : ℕ) (z : Data m n) (u : Wt n) : Trial m n :=
  let I : Info m n := (z.1,z.2.1,u)
  outcome B (select i I (P.split (I,z.2.2,rate u b J)) (radius u b))

theorem sample_ok (hs : Sizes m n b J) (hu : Bounded u b k) (hk : k ≤ iterations b J) :
    Hit G w b J u (sample P B i b (G,w,incident G) u) := by
  let h := radius u b
  let f := P.split ((G,w,u),incident G,rate u b J)
  let e := biggest i (score G w u f h)
  let v := score G w u f h e
  let s := fire G f e v
  have hf : Done G w u h (rate u b J) f := P.proof (hu.rate hs hk)
  have hh := hu.positive hs.pos hs.budget
  change Hit _ _ _ _ _ ((coord f,v),seen B (m+1) s)
  rw [seen_ok B (hf.short e v)]
  refine ⟨⟨?_,?_,fun {_} ha hw => hf.coord_le ha hw⟩,hf.rise hu.nonneg hh.le e,fun hv =>
    hf.wake (e:=e) hv⟩
  · change 0 ≤ score _ _ _ _ _ _
    unfold score; split <;> simp
  · exact Nat.cast_le (α:=ℝ) |>.mp ((hf.misses_le hu.nonneg hh i).trans (hu.quota hs))

def measure (b : ℕ) (z : Data m n) : ℕ → Stage m n
  | 0 => first (sample P B i b z (fun _ => 1))
  | k+1 =>
    let s := measure b z k
    more s (sample P B i b z s.1)

theorem measure_ok (hs : Sizes m n b J) (hk : k+1 ≤ iterations b J) :
    Ledger G w b J (k+1) (measure P B i b (G,w,incident G) k) := by
  induction k with
  | zero =>
    exact (sample_ok P B i (G:=G) (w:=w) hs (Bounded.start n b) (by omega)).first hs.budget
  | succ k ih =>
    have h := ih (by omega)
    exact h.more (sample_ok P B i hs h.safe (by omega)) hs.budget

def queryQuantile (b : ℕ) (G : Graph m n) (w : Wt n) :=
  (measure P B i b (G,w,incident G) (iterations b J-1)).2

theorem quantile (hs : Sizes m n b J) : Quantile G w b J (queryQuantile P B i b G w) := by
  have hp : 0 < iterations b J := Nat.mul_pos (Nat.mul_pos (by decide) hs.budget) hs.room
  have h := measure_ok P B i (G:=G) (w:=w) hs (k:=iterations b J-1) (by omega)
  rw [Nat.sub_add_cancel hp] at h
  exact h.done hs

end WLMI.Ball
end

/-! # Linear scans in one measurement -/
noncomputable section
namespace WLMI.Ball
open Finset Model Model.Build
variable {K X : Type} [Field K] [DecidableEq K] {m n b J k : ℕ}

def indexCost (r : ℕ) : Build K (fun _ : X => (r:ℝ)) (4+20*r) := by
  apply Build.limit
  · apply Build.equal (f:=fun _ => sumRange fun _ : Fin r => (1:ℝ))
    · unfold sumRange; apply Build.fold <;> chrom
    · intro x; simp [sumRange_eq]
  · ring_nf; omega

def useLabel {f : X → Labels m n} {g : X → Fin m}
    (hp : Build K f b) (hq : Build K g k) :
    Build K (fun z => Ball.read (f z) (g z)) (b+2*k+40) := by
  apply Build.limit
  · unfold Ball.read
    apply getD
    · exact Build.read hp hq
    · exact pair hq (pair (atom .zero) (pair (atom .zero) (atom .emptyList)))
  · omega

def coordCode : Build K (@coord m n) (60*(m+1)) := by
  apply Build.limit
  · exact table ((useLabel (atom .fst) (atom .snd)).proj₂.proj₂.proj₁)
  · ring_nf; omega

def fireCode : Build K (fun z : Local m n => fire z.1 z.2.1 z.2.2.1 z.2.2.2) 420 := by
  apply Build.limit
  · let g := atom (.fst (X:=Graph m n) (Y:=Labels m n × Fin n × ℝ)) (K:=K)
    let v := Build.read g (atom .snd).proj₂.proj₁
    exact Build.cond (rlt (atom .zero) (atom .snd).proj₂.proj₂)
      (pair (push (atom .snd).proj₂.proj₁
        (useLabel (atom .snd).proj₁ v.proj₁).proj₂.proj₂.proj₂)
        (useLabel (atom .snd).proj₁ v.proj₂).proj₂.proj₂.proj₂)
      (pair (atom .emptyList) (atom .emptyList))
  · decide

def outcomeCode (B : Flags K n J) :
    Build K (@outcome K _ _ m n J B) (400000*(m+n+1)*(J+1)) := by
  apply Build.limit
  · exact pair (pair ((atom .snd).proj₁.seq coordCode) (atom .snd).proj₂.proj₂) (fireCode.seq (seenCode B (m+1)))
  · ring_nf; omega

def biggestCode (i : Fin n) : Build K (biggest i) (400*(n+1)) := by
  apply Build.limit
  · unfold biggest
    apply proj₂; apply getD
    · apply scanCode
      unfold bidFor; chrom
    · exact pair key0 (atom (.index i))
  · ring_nf; omega

abbrev Scene (m n : ℕ) := Info m n × Labels m n × ℝ
abbrev Evaluate (m n : ℕ) := Scene m n × Fin n

def view (z : Evaluate m n) :=
  score z.1.1.1 z.1.1.2.1 z.1.1.2.2 z.1.2.1 z.1.2.2 z.2

def scoreCode : Build K (@view m n) 1500 := by
  let x := atom (.fst (X:=Scene m n) (Y:=Fin n)) (K:=K)
  let e := Build.read x.proj₁.proj₁ (atom .snd)
  let q := useLabel x.proj₂.proj₁ e.proj₁
  let p := useLabel x.proj₂.proj₁ e.proj₂
  apply Build.limit
  · exact Build.branch (bandB (ntag q.proj₁ p.proj₁)
      (rle (Build.read x.proj₁.proj₂.proj₂ (atom .snd)) x.proj₂.proj₂))
      (rabs (rsub (Build.read x.proj₁.proj₂.proj₁ (atom .snd))
        (rsub p.proj₂.proj₂.proj₁ q.proj₂.proj₂.proj₁))) (atom .zero)
  · decide

def selectCode (i : Fin n) : Build K (fun z : Scene m n => select i z.1 z.2.1 z.2.2)
    (5000*(n+1)) := by
  apply Build.limit
  · apply share (f:=fun z : Scene m n => score z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2)
      (g:=fun z v => (z.1.1,z.2.1,biggest i v,v (biggest i v)))
    · apply table; exact scoreCode
    · let t := (atom (.snd (X:=Scene m n) (Y:=Wt n)) (K:=K)).seq (biggestCode i)
      exact pair (atom .fst).proj₁.proj₁ (pair (atom .fst).proj₂.proj₁
        (pair t (Build.read (atom .snd) t)))
  · ring_nf; omega

def loadCode : Build K (@load n) (4+40*n) := by
  apply Build.limit
  · apply Build.equal (f:=fun u : Wt n => sumRange u)
    · unfold sumRange; apply Build.fold <;> chrom
    · intro u; exact sumRange_eq _
  · ring_nf; omega

def radiusCode (b : ℕ) :
    Build K (fun u : Wt n => radius u b) (4000*(n+b+1)) := by
  apply Build.limit
  · apply Build.equal (f:=fun u : Wt n => load u / ((↑(96:ℕ):ℝ)*b))
    · exact rd loadCode (rt (indexCost 96) (indexCost b))
    · intro u; unfold radius; norm_num
  · omega

def rateCode (b J : ℕ) : Build K (fun u : Wt n => rate u b J) (5000*(n+b+J+1)) := by
  apply Build.limit
  · apply Build.equal (f:=fun u : Wt n => (↑(4:ℕ):ℝ)*J / radius u b)
    · exact rd (rt (indexCost 4) (indexCost J)) (radiusCode b)
    · intro u; unfold rate; norm_num
  · omega

end WLMI.Ball
end

/-!
# The quantile theorem, including the cost of building the graph

All powers and logarithms used as loop dimensions depend only on sizes.
The incidence lists are constructed once before the iterative part.
-/
noncomputable section
namespace WLMI.Ball
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {m n b J k : ℕ}

def edgeTime (m n b J : ℕ) := 50000000*(m+n+b+1)*(J+1)
def time (m n b J : ℕ) := 500*(m+1)*(n+1)+iterations b J*edgeTime m n b J
abbrev Input (m n : ℕ) := Data m n × Wt n

variable (P : Engine K m n J) (B : Flags K n J) (i : Fin n)

def supplyCode (b J : ℕ) : Build K (fun z : Input m n =>
    (((z.1.1,z.1.2.1,z.2),z.1.2.2,rate z.2 b J) : Supply m n))
    (5100*(n+b+J+1)) := by
  apply Build.limit
  · exact pair (pair (atom .fst).proj₁ (pair (atom .fst).proj₂.proj₁ (atom .snd)))
      (pair (atom .fst).proj₂.proj₂ ((atom .snd).seq (rateCode b J)))
  · omega

def sampleCode (b : ℕ) :
    Build K (fun z : Input m n => sample P B i b z.1 z.2)
      (41000000*(m+n+b+1)*(J+1)) := by
  apply Build.limit
  · exact ((pair (pair (atom .fst).proj₁ (pair (atom .fst).proj₂.proj₁ (atom .snd)))
      (pair ((supplyCode b J).seq P.code) ((atom .snd).seq (radiusCode b)))).seq
      (selectCode i)).seq (outcomeCode B)
  · ring_nf; omega

def firstCode : Build K (@first m n) (300*(n+1)) := by
  apply Build.limit
  · exact pair ((pair (table (f:=fun _ : Trial m n => fun _ : Fin n => (1:ℝ)) (atom .one))
      (atom .snd)).seq weightCode) (atom .fst)
  · ring_nf; omega

def moreCode : Build K (fun z : Stage m n × Trial m n => more z.1 z.2) (400*(n+1)) := by
  apply Build.limit
  · unfold more best
    apply pair
    · exact (pair (atom .fst).proj₁ (atom .snd).proj₂).seq weightCode
    · chrom
  · norm_num; omega

def measureCode (b : ℕ) (k : ℕ) :
    Build K (fun z : Data m n => measure P B i b z k) ((k+1)*edgeTime m n b J) := by
  induction k with
  | zero =>
    simp only [measure]
    apply Build.limit
    · exact ((pair (atom .copy) (table (f:=fun _ : Data m n => fun _ : Fin n => (1:ℝ))
        (atom .one))).seq (sampleCode P B i b)).seq firstCode
    · unfold edgeTime; ring_nf; omega
  | succ k ih =>
    simp only [measure]
    apply Build.limit
    · exact share (g:=fun z s => more s (sample P B i b z s.1)) ih
        ((pair (atom .snd) ((pair (atom .fst) (atom .snd).proj₁).seq (sampleCode P B i b))).seq
          moreCode)
    · rw [Nat.succ_mul (k+1)]
      unfold edgeTime; ring_nf; omega

def quantileCode (hp : 0 < iterations b J) :
    Build K (fun z : Graph m n × Wt n => queryQuantile P B i b z.1 z.2) (time m n b J) := by
  apply Build.limit
  · exact ((pair (atom .fst) (pair (atom .snd) ((atom .fst).seq incidentCode))).seq
      (measureCode P B i b (iterations b J-1))).proj₂
  · unfold time
    rw [Nat.sub_add_cancel hp]
    ring_nf; omega

structure Device (K : Type) [Field K] [DecidableEq K] (m n b J : ℕ) where
  out : Graph m n → Wt n → Result m
  code : Build K (fun z : Graph m n × Wt n => out z.1 z.2) (time m n b J)
  spec : ∀ G w, Quantile G w b J (out G w)

def device (hm : 0 < m) (hs : Sizes m n b J) : Device K m n b J :=
  let hp := hs.log
  let T : Engine K m n J := engine J hm hs.pos (by omega) (by omega)
  let H : Flags K n J := Buffer.balanced J hs.pos (by omega)
  let j : Fin n := ⟨0,hs.pos⟩
  ⟨queryQuantile T H j b,quantileCode T H j (Nat.mul_pos (Nat.mul_pos (by decide) hs.budget) hs.room),
    fun _ _ => quantile T H j hs⟩

theorem linear (hs : Sizes m n b J) (hb : b ≤ 2*n) :
    time m n b J ≤ 3000*n^2 + 3000000000*b*n*(J+1)^2 := by
  have hm := hs.small
  have hn := hs.pos
  unfold time edgeTime iterations
  calc
    _ ≤ 500*(3*n)*(2*n)+8*b*(J+1)*(50000000*(6*n)*(J+1)) := by gcongr <;> omega
    _ ≤ _ := by
      ring_nf; omega

end WLMI.Ball
end
