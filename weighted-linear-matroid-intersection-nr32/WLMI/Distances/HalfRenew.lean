import WLMI.Distances.HalfChoice
import WLMI.Delay.SparsePhase
import WLMI.Scaling.LayerDigitCost

/-! # Source initialization in the two-stage graph -/
noncomputable section
namespace WLMI.Half
open Function Delay Near Conga Layer LV
variable {K : Type} [Field K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {s t a b : Key}
  {U : Parts K r n d} {z : Tree r n} {c : Cols r n} {B : Bank K r n d k}
open Model Model.Build
variable [DecidableEq K] {X Y : Type} {A₀ B₀ : ℕ}

def seed (k : ℕ) (m : Data K r n d) (is : List (Fin r)) : Bank K r n d k :=
  is.foldr (fun i B => event (blue m.2.1 m.1.2.1 m.1.1.2) (openSet (n+r)) k B (give m i))
    (Conga.empty k (k+1))

def started (m : Data K r n d) (is : List (Fin r)) (x : Point K r n d) :=
  ∃ i ∈ is, (give m i).1 = Option.some x

omit [DecidableEq K] in
theorem seed_ok (m : Data K r n d) (is : List (Fin r)) (hk : is.length < 2^k) :
    Ready (blue m.2.1 m.1.2.1 m.1.1.2) (openSet (n+r)) (started m is)
      k (k+1) (seed k m is) ∧ Conga.mass k (k+1) (seed k m is) = is.length := by
  induction is with
  | nil =>
    have he : started m [] = fun _ => False := by ext; simp [started]
    rw [he]
    exact ⟨empty_ready _ _ _ _,(empty_mass _ _).1⟩
  | cons i is ih =>
    rw [List.length_cons] at hk
    obtain ⟨ha,hb⟩ := ih (by omega)
    have h₁ : started m (i :: is) = includes (started m is) (give m i).1 := by
      ext w
      simp [includes,started,or_comm]
    rw [h₁,List.length_cons]
    obtain ⟨hc,hd⟩ := event_ok (give m i) ha (by omega)
    exact ⟨hc,hd.trans (by rw [hb])⟩

omit [DecidableEq K] in
theorem start (g : Legal S x y p q) (U : Parts K r n d) (hk : n+r+r < 2^k) :
    OK S U x y p q (initial S.1.2) (fun _ => none)
      (seed k (data S U x y p q) (List.finRange r)) := by
  let m := data S U x y p q
  obtain ⟨ha,hb⟩ := seed_ok (k := k) m (List.finRange r) (by simp; omega)
  have h₁ : mask (initial S.1.2) (fun _ => none) = openSet (n+r) := by
    funext w
    obtain ⟨w,rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective w
    cases w <;> simp [mask,initial,openSet]
  have h₂ : red U x q (initial S.1.2) (fun _ => none) = started m (List.finRange r) := by
    funext w; apply propext
    constructor
    · rintro (⟨i,s,hi,rfl⟩|⟨_,_,_,h,_⟩)
      · simp [initial] at hi
        exact ⟨i,by simp,by simp [give,m,data,hi.1,hi.2]⟩
      · contradiction
    · rintro ⟨i,_,hi⟩
      simp [give,m,data] at hi
      exact .inl ⟨i,0,by simp [initial,hi.1],hi.2⟩
  refine ⟨Paths.start g,by rw [h₁,h₂]; exact ha,?_⟩
  change Conga.mass _ _ (seed k m (List.finRange r)) + _ < _
  rw [h₁,hb]
  simp [leftOver,openSet]; omega

abbrev Kit (K : Type) [Field K] [DecidableEq K] (r n d N h l : ℕ) :=
  Device K (Payload r n) (d+d) (n+r) N h l

abbrev Raw (K : Type) (r n d N l : ℕ) := Data K r n d × Bits N l
variable (J : Kit K r n d N h l)

def spawnFee (d r n k h l : ℕ) :=
  cloudTime d r n + 150+5*k+(n+r)*(2*unitFee (d+d) h l+6)

def blankCode (k : ℕ) : Build K (fun z : Raw K r n d N l =>
    Conga.encode J k (blue z.1.2.1 z.1.1.2.1 z.1.1.1.2) (openSet (n+r))
      (Conga.empty k (k+1)) z.2) (spawnFee d r n k h l) := by
  apply Build.limit
  · exact (pair (atom .snd)
      (pair ((atom .fst).seq blueCode) (table (atom .yes)))).seq (spawn J k)
  · unfold spawnFee; ring_nf; omega

variable (P : Inserter J k (k+1))

abbrev SeedArg (k : ℕ) := Raw K r n d N l × Fin r × Conga.Set J k
def addOne : Cmd K (SeedArg J k) (Conga.Set J k) :=
  .seq (.pair (.seq (.atom .snd) (.atom .snd))
    (.seq (.pair (.seq (.atom .fst) (.atom .fst)) (.seq (.atom .snd) (.atom .fst)))
      giveCode.program)) (operation J P)

def build : Cmd K (Raw K r n d N l) (Conga.Set J k) :=
  .fold r (blankCode J k).program (addOne J P)

def perRow (d h l k : ℕ) := 300+90*d+rate (d+d) h l k

def beginFee (d r n k h l : ℕ) := 1+spawnFee d r n k h l+r*perRow d h l k

theorem build_aux (m : Data K r n d) (is : List (Fin r)) :
    Likely (fun w : Bits N l =>
      let g := blue m.2.1 m.1.2.1 m.1.1.2
      let out := foldRun (fun i B => (addOne J P).run ((m,w),i,B))
        ((blankCode J k).program.run (m,w)) is
      out.1 = Conga.encode J k g (openSet (n+r)) (seed k m is) w ∧
        out.2+credit (d+d) h l k (seed k m is) ≤
          spawnFee d r n k h l+is.length*perRow d h l k) (is.length*danger (n+r) N) := by
  induction is with
  | nil =>
    apply certain
    intro w
    obtain ⟨ha,hb⟩ := (blankCode J k).spec (m,w)
    refine ⟨ha,?_⟩
    simp only [seed,foldRun,List.foldr_nil,Conga.credit,(empty_mass _ _).2,zero_mul,
      List.length_nil,add_zero]
    exact hb
  | cons i is ih =>
    rw [List.length_cons,Nat.succ_mul _ (danger (n+r) N)]
    let g := blue m.2.1 m.1.2.1 m.1.1.2
    let v := openSet (n+r)
    have ha := operation_ok J P g v (seed k m is) (give m i)
    apply (ih.and ha).map
    rintro w ⟨⟨he,ht⟩,⟨he',ht'⟩⟩
    obtain ⟨hc,hb⟩ := (giveCode (K := K)).spec (m,i)
    simp only [foldRun] at he ht
    simp only [foldRun,List.foldr_cons,he]
    simp only [addOne,Cmd.run,Atom.ticks,addCost,hc] at ht ⊢
    refine ⟨he',?_⟩
    rw [Nat.succ_mul is.length (perRow d h l k)]
    simp only [perRow,seed,List.foldr_cons,g,v] at ht ht' ⊢
    omega

theorem build_ok (m : Data K r n d) :
    Likely (fun w : Bits N l =>
      let g := blue m.2.1 m.1.2.1 m.1.1.2
      let B := seed k m (List.finRange r)
      let out := (build J P).run (m,w)
      out.1 = Conga.encode J k g (openSet (n+r)) B w ∧
      out.2+credit (d+d) h l k B ≤ beginFee d r n k h l) (r*danger (n+r) N) := by
  have hh := build_aux J P m (List.finRange r)
  simp only [List.length_finRange] at hh
  apply hh.map
  intro w hw
  refine ⟨hw.1,?_⟩
  dsimp only [build,Cmd.run,addCost,beginFee]
  rw [Nat.add_assoc,Nat.add_assoc]
  exact Nat.add_le_add_left hw.2 _

end WLMI.Half
end

/-! # Coupling the actual candidate index and the price search -/
noncomputable section
namespace WLMI.Half
open Function Delay Near Conga Layer LV
variable {K : Type} [Field K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {s t a b : Key}
  {U : Parts K r n d} {z : Tree r n} {c : Cols r n} {B : Bank K r n d k}
open Model Model.Build
variable [DecidableEq K] {X Y : Type} {A₀ B₀ : ℕ}
variable (J : Kit K r n d N h l) (P : Inserter J k (k+1))

abbrev State (k : ℕ) := Tree r n × Conga.Set J k
abbrev Context (k : ℕ) := Raw K r n d N l × State J k

def readFee (r d k : ℕ) := 1700+1500*r+200*d+200*k
def readStep (k : ℕ) :
    Build K (fun v : Context J k => decideStep v.1.1 v.2.1 (pick J k (k+1) v.2.2.2))
      (readFee r d k) := by
  apply Build.limit
  · exact (pair (atom .fst).proj₁
      (pair (atom .snd).proj₁ ((atom .snd).proj₂.seq (lookup J k)))).seq decisionCode
  · unfold readFee; omega

def step : Cmd K (Context J k) (State J k ⊕ Prices r) :=
  .sum (readStep J k).program
    (.seq (.pair (.seq (.atom .snd) (.atom .fst))
      (.seq (.pair (.seq (.atom .fst) (.seq (.atom .snd) (.atom .snd)))
        (.seq (.atom .snd) (.atom .snd))) (operation J P))) (.atom .left))
    (.seq (.atom .snd) (.atom .right))

def stepFee (r d h l k : ℕ) := 30+readFee r d k+rate (d+d) h l k

def state (m : Data K r n d) (z : Tree r n) (c : Cols r n) (B : Bank K r n d k)
    (w : Bits N l) : State J k :=
  (z,Conga.encode J k (blue m.2.1 m.1.2.1 m.1.1.2) (mask z c) B w)

theorem read_ok (m : Data K r n d) (w : Bits N l) :
    let out := (readStep J k).program.run ((m,w),state J m z c B w)
    out.1 = decideStep m z (best J.T k (k+1) B) ∧ out.2 ≤ readFee r d k := by
  obtain ⟨ha,hb⟩ := (readStep J k).spec ((m,w),state J m z c B w)
  simp only [state,Conga.encode,pick_ok] at ha
  exact ⟨ha,hb⟩

theorem step_left (m : Data K r n d) {z' : Tree r n} {a : Edit K r n d}
    (he : decideStep m z (best J.T k (k+1) B) = Sum.inl (z',a))
    {c' : Cols r n} (hm : mask z' c' = restrict (mask z c) a.2) :
    Likely (fun w : Bits N l =>
      let B' := event (blue m.2.1 m.1.2.1 m.1.1.2) (mask z c) k B a
      let out := (step J P).run ((m,w),state J m z c B w)
      out.1 = Sum.inl (state J m z' c' B' w) ∧
      out.2+3+credit (d+d) h l k B' ≤ stepFee r d h l k+credit (d+d) h l k B)
      (danger (n+r) N) := by
  apply (operation_ok J P (blue m.2.1 m.1.2.1 m.1.1.2) (mask z c) B a).map
  intro w hw
  obtain ⟨ha,hb⟩ := read_ok (B := B) (z := z) (c := c) J m w
  simp only [step,Cmd.run,ha,he,addCost,Atom.ticks]
  constructor
  · simp only [state,hm,hw.1]
  · have ht := hw.2
    dsimp only [state,stepFee] at hb ⊢
    omega

theorem step_right (m : Data K r n d) (w : Bits N l) {res : Prices r}
    (he : decideStep m z (best J.T k (k+1) B) = Sum.inr res) :
    let out := (step J P).run ((m,w),state J m z c B w)
    out.1 = Sum.inr res ∧ out.2+3 ≤ stepFee r d h l k := by
  obtain ⟨ha,hb⟩ := read_ok (B := B) (z := z) (c := c) J m w
  simp only [step,Cmd.run,ha,he,addCost,Atom.ticks]
  refine ⟨trivial,?_⟩
  unfold stepFee; omega

variable {b₀ b₁ : ℕ} (H : Fast.TreeCost K (Fin r) r b₀ b₁)
  {R : Finset (Fin n)} {t₀ : ℕ}

theorem walk (ho : OK S U x y p q z c B) (hu : Fits S U)
    (hv : WLMI.Valid D F S) (g : Legal S x y p q)
    (hc : Common D F R) (hr : R.card = r) (hf : 0 < defect S)
    (ht : leftOver (mask z c) < t₀) :
    Likely (fun w : Bits N l =>
      let m := data S U x y p q
      let out := loopRun (fun z' => (step J P).run ((m,w),z')) t₀ (state J m z c B w)
      out.1 = Option.some (adjust H S (weight p q) x y) ∧
      out.2 ≤ 1+t₀*stepFee r d h l k+credit (d+d) h l k B)
      (t₀*danger (n+r) N) := by
  let m := data S U x y p q
  induction t₀ generalizing z c B with
  | zero => omega
  | succ t₀ ih =>
    have hw := ho.next H J.T hu hv g hc hr hf
    cases he : decideStep m z (best J.T k (k+1) B) with
    | inr res =>
      unfold m at he
      rw [he] at hw
      change adjust H S (weight p q) x y = res at hw
      apply certain
      intro w
      obtain ⟨ha,hb⟩ := step_right (c := c) J P _ w he
      dsimp only
      rw [loopRun,ha,hw]
      refine ⟨rfl,?_⟩
      dsimp only [addCost]
      rw [Nat.succ_mul t₀ (stepFee r d h l k)]
      omega
    | inl u =>
      rcases u with ⟨z',a⟩
      unfold m at he
      rw [he] at hw
      obtain ⟨c',hm,hl,ho'⟩ := hw
      have ha := step_left J P _ he hm
      have hb := ih ho' (by omega)
      rw [Nat.succ_mul t₀ (danger (n+r) N),Nat.add_comm (t₀*danger (n+r) N)]
      apply (ha.and hb).map
      rintro w ⟨⟨hw,ht⟩,⟨hw',ht'⟩⟩
      dsimp only; rw [loopRun,hw]
      refine ⟨hw',?_⟩
      dsimp only [addCost]
      rw [Nat.succ_mul t₀ (stepFee r d h l k)]
      dsimp only [data] at ht ht' ⊢
      omega

end WLMI.Half
end

/-! # One complete price adjustment on factored inputs -/
noncomputable section
namespace WLMI.Half
open Function Delay Near Conga Layer LV
variable {K : Type} [Field K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {s t a b : Key}
  {U : Parts K r n d} {z : Tree r n} {c : Cols r n} {B : Bank K r n d k}
open Model Model.Build
variable [DecidableEq K] {X Y : Type} {A₀ B₀ : ℕ}
variable (J : Kit K r n d N h l) (P : Inserter J k (k+1))

def prepareCode :
    Build K (fun v : Raw K r n d N l => initial v.1.2.2.1) (30+r*60) := by
  apply Build.limit
  · exact (atom .fst).proj₂.proj₂.proj₁.seq Build.initCode
  · omega

def search : Cmd K (Raw K r n d N l) (Option (Prices r)) :=
  .repeatUntil (n+r+1) (.pair prepareCode.program (build J P)) (step J P)

def searchFee (n r d h l k : ℕ) :=
  40+r*60+beginFee d r n k h l+(n+r+1)*stepFee r d h l k

def searchRisk (n r N : ℕ) := r*danger (n+r) N+(n+r+1)*danger (n+r) N

variable {b₀ b₁ : ℕ} (H : Fast.TreeCost K (Fin r) r b₀ b₁)

theorem search_ok (hk : n+r+r < 2^k) (hu : Fits S U)
    (hv : WLMI.Valid D F S) (g : Legal S x y p q)
    {R : Finset (Fin n)} (hc : Common D F R) (hr : R.card = r) (hf : 0 < defect S) :
    Likely (fun w : Bits N l =>
      let out := (search J P).run (data S U x y p q,w)
      out.1 = Option.some (adjust H S (weight p q) x y) ∧ out.2 ≤ searchFee n r d h l k)
      (searchRisk n r N) := by
  let m := data S U x y p q
  have h₁ : mask (initial S.1.2) (fun _ => none) = openSet (n+r) := by
    funext w
    obtain ⟨w,rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective w
    cases w <;> simp [mask,initial,openSet]
  have h₂ : leftOver (mask (initial S.1.2) (fun _ => none)) < n+r+1 := by
    simp [h₁,leftOver,openSet]
  have ha := build_ok J P m
  have hb := walk J P H (start g U hk) hu hv g hc hr hf h₂
  apply (ha.and hb).map
  rintro w ⟨⟨he,ht⟩,⟨he',ht'⟩⟩
  obtain ⟨h₃,h₄⟩ := (prepareCode (K := K)).spec (m,w)
  dsimp only [m] at he ht h₃ h₄
  simp only [search,Cmd.run,addCost,he,h₃]
  simp only [state,h₁] at he' ht'
  refine ⟨he',?_⟩
  unfold searchFee
  dsimp only [data] at ht ht' h₄ ⊢
  have aux (a b c t r h j : ℕ) (ha : a ≤ 30+r*60) (hb : b+t ≤ h)
      (hc : c ≤ 1+j+t) : a+b+1+1+c ≤ 40+r*60+h+j := by omega
  exact aux _ _ _ _ _ _ _ h₄ ht ht'

end WLMI.Half
end

/-! # Preparing both inner-product representations from pending pivots -/
noncomputable section
namespace WLMI.Half
open Function Delay Near Conga Layer LV
variable {K : Type} [Field K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {s t a b : Key}
  {U : Parts K r n d} {z : Tree r n} {c : Cols r n} {B : Bank K r n d k}
open Model Model.Build
variable [DecidableEq K] {X Y : Type} {A₀ B₀ : ℕ}
open MM

def factor (A : Box K r n k l) : Part K r n (r+k) :=
  ((fun i => Half.join (fun j => if i = j then 1 else 0) (A.U.row i)),
    (fun e => Half.join (A.A.col e) (A.Q.col e)))

omit [DecidableEq K] in
theorem factor_eq {A : Box K r n k l} {s t : ℕ} (ha : Delay.Ready A s t A.out) :
    Fitted A.out (factor A) := by
  intro i e
  dsimp only [factor]
  rw [join_dot,← ha.right,Matrix.add_apply]
  congr 1
  · simp [dotProduct,ite_mul,Matrix.col_apply]

def width (r : ℕ) := r+outer r
abbrev Pieces (K : Type) (r n : ℕ) := Parts K r n (width r)
def factors (z : Sparse.Thin K r n) : Pieces K r n := (factor z.A.1,factor z.B.1)

omit [DecidableEq K] in
theorem factors_eq {z : Sparse.Thin K r n} (h : Sparse.Honest z.1) :
    Fits z.pair (factors z) := ⟨factor_eq h.left,factor_eq h.right⟩

theorem width_le (hr : 0 < r) : width r ≤ 1025*r := by
  unfold width; have := outer_hi hr; omega

def preparation (r n k l : ℕ) :=
  5+r*(20+80*r+250*k)+n*(30+80*r+40*k+queryBill k l)

def factorCode : Build K (@factor K _ n r k l) (preparation r n k l) := by
  apply Build.limit
  · unfold factor
    apply pair
    · apply table; apply combine
      · apply table; apply Build.cond
        · scalar
        · exact atom .kone
        · exact atom .kzero
      · exact leftSlice
    · apply table; apply combine
      · exact (pair (atom .fst).proj₁ (atom .snd)).seq getCol
      · exact rightQuery
  · unfold preparation; norm_num; ring_nf; omega

theorem preparation_le (hr : 0 < r) (hn : r ≤ n) :
    preparation r n (outer r) (inner r) ≤ 1000000*n*r := by
  have h₁ := Nat.mul_le_mul_left n (Delay.query_le hr)
  have h₂ := Nat.mul_le_mul_left n (outer_hi hr)
  have h₃ := Nat.mul_le_mul_left r (outer_hi hr)
  have h₄ := Nat.mul_le_mul_right r hn
  have h₅ := Nat.le_mul_of_pos_right n hr
  unfold preparation
  ring_nf at h₁ h₂ h₃ h₄ ⊢; omega

def factorsCode (hr : 0 < r) (hn : r ≤ n) :
    Build K (fun z : Sparse.Thin K r n => factors z) (2100000*n*r) := by
  apply Build.limit
  · exact pair ((atom .fst).proj₁.proj₁.seq factorCode) ((atom .fst).proj₂.proj₁.seq factorCode)
  · have h₁ := preparation_le hr hn
    have h₂ := Nat.le_mul_of_pos_right n hr
    ring_nf at h₁ ⊢; omega

end WLMI.Half
end

/-! # Minimum row prices on the support of each column -/
noncomputable section
namespace WLMI.Half
open Function Delay Near Conga Layer LV
variable {K : Type} [Field K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {s t a b : Key}
  {U : Parts K r n d} {z : Tree r n} {c : Cols r n} {B : Bank K r n d k}
open Model Model.Build
variable [DecidableEq K] {X Y : Type} {A₀ B₀ : ℕ}

def sources (V : Part K r n d) (x : Wt r) : Cloud K d r :=
  fun i => (price (x i),V.1 i)

def minPrice (x : Wt r) (s : ℝ) : Option (Fin r) → ℝ
  | none => s
  | Option.some i => min s (x i)

variable {V : Part K r n d}

theorem minimum (hv : Fitted D V) (x : Wt r) (p : Wt n) (e : Fin n) :
    minPrice x (p e) (nearest (sources V x) (openSet r) (V.2 e)) = reprice D x p e := by
  have hh (i : Fin r) : nextTo (sources V x) (openSet r) (V.2 e) i ↔ D i e ≠ 0 := by
    simp [nextTo,sources,openSet,dotProduct_comm (V.2 e),hv i e]
  obtain ⟨hp,ha⟩ := reprice_le D x p e
  cases he : nearest (sources V x) (openSet r) (V.2 e) with
  | none =>
    exact le_antisymm (le_reprice le_rfl (fun i hi => (missing he i ((hh i).mpr hi)).elim)) hp
  | some i =>
    obtain ⟨hi,hm⟩ := found he
    exact le_antisymm
      (le_reprice (min_le_left ..) (fun j hj => (min_le_right ..).trans
        (real_mono (hm j ((hh j).mpr hj)))))
      (le_min hp (ha _ ((hh _).mp hi)))

variable (A : Near.Oracle K d r N h l)

def renew (w : Bits N l) (V : Part K r n d) (x : Wt r) (p : Wt n) (e : Fin n) :=
  minPrice x (p e) (A.query (A.encode w (sources V x) (openSet r)) (V.2 e))

theorem renew_ok (hv : Fitted D V) (x : Wt r) (p : Wt n) :
    Likely (fun w : Bits N l => renew A w V x p = reprice D x p) (n*(2*r)) := by
  have h := Likely.all (fun e : Fin n => A.exact (sources V x) (openSet r) (V.2 e))
  rw [Fintype.card_fin] at h
  apply h.map
  intro w hw; funext e
  rw [renew,hw,minimum hv]

abbrev RenewIn (K : Type) (r n d N l : ℕ) := Bits N l × Part K r n d × Wt r × Wt n

def minCode : Build K (fun z : Wt r × ℝ × Option (Fin r) => minPrice z.1 z.2.1 z.2.2) 80 := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Wt r × ℝ × Option (Fin r) => z.2.2)
      (f := fun z => z.2.1) (g := fun z i => min z.2.1 (z.1 i)) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · simp only [min_def]; scalar
    · intro z; unfold minPrice; cases z.2.2 <;> rfl
  · norm_num

def renewFee (r n d h l : ℕ) :=
  30+r*(70+unitFee d h l)+n*(150+unitFee d h l)

def renewCode : Build K (fun z : RenewIn K r n d N l => renew A z.1 z.2.1 z.2.2.1 z.2.2.2)
    (renewFee r n d h l) := by
  apply Build.limit
  · apply Build.share
      (f := fun z : RenewIn K r n d N l =>
        A.encode z.1 (sources z.2.1 z.2.2.1) (openSet r))
      (g := fun z t e => minPrice z.2.2.1 (z.2.2.2 e) (A.query t (z.2.1.2 e)))
    · apply Build.seq (q := A.load) (f := fun z : RenewIn K r n d N l =>
        (z.1,sources z.2.1 z.2.2.1,openSet r))
      apply pair
      · scalar
      · apply pair
        · apply table; unfold sources; scalar
        · exact table (atom .yes)
    · apply table
      apply Build.seq (q := minCode)
        (f := fun z : (RenewIn K r n d N l × A.Data) × Fin n =>
          (z.1.1.2.2.1,z.1.1.2.2.2 z.2,A.query z.1.2 (z.1.1.2.1.2 z.2)))
      apply pair
      · scalar
      · apply pair
        · scalar
        · apply Build.seq (q := A.ask)
            (f := fun z : (RenewIn K r n d N l × A.Data) × Fin n => (z.1.2,z.1.1.2.1.2 z.2))
          scalar
  · unfold renewFee; ring_nf; omega

end WLMI.Half
end
