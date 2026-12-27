import WLMI.BodyHeight.Bounds

/-! # An independent denominator bound for the real sort alone

A product of naturals is unconditionally accepted. The only numerical
conditions are on the real operands. All runtime branches, even those
selected by unconstrained field arithmetic, are covered.
-/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits Setup
variable {n k b c D d r : ℕ} {x : V}

def RealLeaves (D b : ℕ) := Args (fun v => RealAt D b v.weight)

theorem RealLeaves.mono (h : RealLeaves D b x) (hc : b ≤ c) : RealLeaves D c x :=
  Args.mono h fun _ ⟨q,e,hq⟩ => ⟨q,e,hq.mono hc⟩

theorem RealLeaves.scale (h : RealLeaves D b x) (hc : d ≤ 2^c) :
    RealLeaves (D*d) (b+c) x :=
  Args.mono h fun _ ⟨q,e,hq⟩ => ⟨q,e,hq.scale hc⟩

theorem RealLeaves.cover (h : Covered D b x) : RealLeaves D b x := by
  induction h with
  | nat => exact Args.nat (RealAt.zero ..)
  | int => exact Args.int (RealAt.zero ..)
  | real h => exact Args.real h
  | unit => exact .unit
  | field => exact .field
  | bit => exact .bit
  | empty => exact .empty
  | prod _ _ i j => exact .prod i j
  | full _ i => exact .full i
  | left _ i => exact .left i
  | right _ i => exact .right i
  | stack _ i => exact .stack i
  | array _ i => exact .array i

def RealGuard (k : ℕ) (o : Instruction) (x : V) :=
  o ≠ .nmul → Guard k o x

theorem real_step {o : Instruction} (hb : D ≤ 2^b) (hx : RealLeaves D b x)
    (hs : RealGuard k o x) :
    ∃ e : ℕ, 0 < e ∧ e ≤ 2^k ∧ RealLeaves (D*e) (b+(k+2)) (o.apply x) := by
  have same : ∀ y, RealLeaves D (b+(k+2)) y →
      ∃ e : ℕ, 0 < e ∧ e ≤ 2^k ∧ RealLeaves (D*e) (b+(k+2)) y :=
    fun y hy => ⟨1,by decide,Nat.two_pow_pos _,by simpa only [Nat.mul_one] using hy⟩
  have g := hx.mono (Nat.le_add_right b (k+2))
  have ha : RealAt D b x.fst.weight := (Args.fst hx).weight (RealAt.zero ..)
  have hc : RealAt D b x.snd.weight := (Args.snd hx).weight (RealAt.zero ..)
  cases o <;> simp only [Instruction.apply]
  case add => exact same _ ((RealLeaves.cover (Covered.real (ha.add hc))).mono (by omega))
  case sub => exact same _ ((RealLeaves.cover (Covered.real (ha.sub hc))).mono (by omega))
  case one => exact same _ ((RealLeaves.cover (Covered.real (RealAt.one hb))).mono (by omega))
  case rtimes =>
    have hr : ∃ e : ℕ, 0 < e ∧ e ≤ 2^k ∧
        RealAt (D*e) (b+k) (x.fst.weight*x.snd.weight) := by
      rcases hs (by intro h; cases h) with h|h
      · rw [mul_comm]; exact hc.mul h
      · exact ha.mul h
    obtain ⟨e,he,hk,hr⟩ := hr
    exact ⟨e,he,hk,(RealLeaves.cover (Covered.real hr)).mono (by omega)⟩
  case rinv =>
    have hg : RealHeight x.weight k := hs (by intro h; cases h)
    have h := (RealAt.one hb).mul hg.inv
    rw [one_mul] at h
    obtain ⟨e,he,hk,hr⟩ := h
    exact ⟨e,he,hk,(RealLeaves.cover (Covered.real hr)).mono (by omega)⟩
  all_goals apply same
  case fst => exact Args.fst g
  case snd => exact Args.snd g
  case some => exact .full g
  case left => exact .left g
  case right => exact .right g
  case emptyList => exact .stack (by simp)
  case read => exact (Args.fst g).read _
  case pop => exact Args.pop (Args.items g)
  case push =>
    apply Args.stack
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact Args.fst g
    · exact (Args.snd g).items _ hy
  case inside => split; exact .full g; exact .empty
  case separate => split; exact .left g; exact .right (.nat (RealAt.zero ..))
  all_goals first | exact g | exact .empty | exact .bit | exact .field |
    exact .nat (RealAt.zero ..) | exact .int (RealAt.zero ..) | exact .real (RealAt.zero ..)

def real_policy (k : ℕ) : History.Policy (WeightBits.State k) where
  Good s := RealLeaves s.den s.bound
  Ext := WeightBits.Ext
  Static _ := True
  Safe := RealGuard k
  refl := Ext.refl
  trans := Ext.trans
  more := Ext.more
  mono := by
    intro s t n x h hx
    obtain ⟨e,j,hd,he,hb⟩ := h.rescale
    rw [hd,hb]
    exact RealLeaves.scale hx he
  nat := fun _ _ => .nat (RealAt.zero ..)
  prod := Args.prod
  fst := Args.fst
  snd := Args.snd
  inl := Args.out_left
  inr := Args.out_right
  some := Args.maybe
  empty := .empty
  full := Args.full
  items := Args.items
  stack := Args.stack
  array := Args.array
  step := by
    intro s op x hx hs
    obtain ⟨e,he,hk,hy⟩ := real_step s.small hx hs
    have hle : e ≤ 2^(k+2) := hk.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hd : s.den * e ≤ 2^(s.bound+(k+2)) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul s.small hle
    let t : WeightBits.State k := ⟨s.den*e,s.bound+(k+2),Nat.mul_pos s.pos he,hd,by omega⟩
    exact ⟨t,⟨by simp [t],e,k+2,rfl,hle,rfl⟩,hy⟩

theorem real_static (k : ℕ) (t : Twin.Tree) : History.Static (real_policy k) t := by
  induction t <;> simp_all [History.Static,real_policy]

variable {p : Compiler} {A B : Tab ℚ r n} {w : Fin n → ℚ} {ξ : Tape p r n}

def RealClassified (p : Compiler) (A B : Tab ℚ r n) (w : Fin n → ℚ)
    (ξ : Tape p r n) (d : ℕ) : Prop :=
  ∀ e ∈ trace p A B w ξ, e.1 ≠ .nmul →
    Controlled (Level w (width p r n) (trace p A B w ξ) d) e

def RealRun (j : Journal V) (b : ℕ) : Prop :=
  ∃ D, 0 < D ∧ D ≤ 2^b ∧
    (∀ e ∈ j.events, RealLeaves D b e.2 ∧ RealLeaves D b (e.1.apply e.2)) ∧
      RealLeaves D b j.erase.eval.1

theorem real_trace (hb : width p r n ≤ 2^b) (hc : RealClassified p A B w ξ d) :
    RealRun (body p (input A B w) ξ) (budget w b (trace p A B w ξ).length d) := by
  let c := (p.run (r,n)).1.2
  let x : V := .prod (inputValue (input A B w)) ((p.run (r,n)).1.1.load ξ)
  let t := (trace p A B w ξ).length
  let k := (radius w b t)^(d+1)
  have hx : (real_policy k).Good (WeightBits.initial k w) x :=
    RealLeaves.cover (start_good k A B w _ ξ)
  have h := preserve (c:=c) (real_static k _) hx
  have hw : Within b c := hb
  have ha : ∀ a ∈ trace p A B w ξ, opPeak a.1 ≤ 2^b := hw.observed_peak x
  have hg : Checked (real_policy k) (trace p A B w ξ) :=
    fun e he hne => controlled_guard (fun _ hv => level_size hb ha hv) (hc e he hne)
  obtain ⟨s,he,hr,ho⟩ := h.collect hg
  have hs : s.bound ≤ budget w b t d := Ext.growth he
  exact ⟨s.den,s.pos,s.small.trans (Nat.pow_le_pow_right (by decide) hs),
    fun e h => ⟨RealLeaves.mono (hr e h).1 hs,RealLeaves.mono (hr e h).2 hs⟩,
    RealLeaves.mono ho hs⟩

def BoundedRealLevels (p : Compiler) : Prop :=
  ∃ d, ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
    RealClassified p A B w ξ d

theorem BoundedLevels.real (h : BoundedLevels p) : BoundedRealLevels p := by
  obtain ⟨j,h⟩ := h
  exact ⟨j,fun r n A B w ξ e he _ => h r n A B w ξ e he⟩

theorem RealRun.mono {j : Journal V} {a b : ℕ} (h : RealRun j a) (hb : a ≤ b) :
    RealRun j b := by
  obtain ⟨D,hD,he,hr,ho⟩ := h
  exact ⟨D,hD,he.trans (Nat.pow_le_pow_right (by decide) hb),fun e h =>
    ⟨(hr e h).1.mono hb,(hr e h).2.mono hb⟩,ho.mono hb⟩

def ShortRealRun (p : Compiler) : Prop :=
  ∃ M e : ℕ, ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
    RealRun (body p (input A B w) ξ) (M * (inputBits A B w)^e)

theorem real_levels_only (hs : ∃ M e : ℕ, ∀ r n, SetupPeak p r n (M*(1+r+n)^e))
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3)
    (hl : BoundedRealLevels p) : ShortRealRun p := by
  obtain ⟨d,hd⟩ := hl
  obtain ⟨N,f,hcode⟩ := hs
  let F := 1 + 3*D + N + 4
  refine ⟨F^(d+2),(f+4)*(d+2),?_⟩
  intro r n A B w ξ
  let b := inputBits A B w
  let t := (trace p A B w ξ).length
  let m := N*(1+r+n)^f
  have hb : 1 ≤ b := by unfold b inputBits; omega
  have ht' : t ≤ D*b^4 := (Nat.le_add_left ..).trans ((record_count p (input A B w) ξ).trans
    ((ht r n A B w ξ).trans (worst_le A B w D)))
  have hx : 1+r+n ≤ b := by unfold b inputBits; omega
  have h₀ : 1 ≤ b^(f+4) := Nat.one_le_pow _ _ hb
  have h₁ : weightBits w ≤ b^(f+4) :=
    (show weightBits w ≤ b by unfold b inputBits; omega).trans
      (Nat.le_self_pow (by omega) _)
  have h₂ := ht'.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_right hb (Nat.le_add_left 4 f)))
  have h₃ : m ≤ N*b^(f+4) := Nat.mul_le_mul_left N
    ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hb (Nat.le_add_right ..)))
  have h₄ : radius w m t ≤ F*b^(f+4) := by
    unfold radius F
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
    omega
  apply (real_trace (p:=p) (hcode r n).2.2 (hd r n A B w ξ)).mono
  have h₅ : 1 ≤ (radius w m t)^(d+1) := Nat.one_le_pow _ _ (by unfold radius; omega)
  apply (product_step (w:=w) (b:=m) (t:=t) h₅).trans
  rw [← pow_succ, pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h₄ _

end WLMI.BodyHeight
