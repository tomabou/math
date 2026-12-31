import NR53.ShellTrace
import NR53.ShellGate

/-! Changing only the grade of the isolated test position preserves every reached predecessor, including after restriction to stored record numbers. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Shell
open Reel NR53.Topology UMP.Shell UMP.Shell.Chain UMP.Shell.Chain.Probe
open UMP.Shell.Chain.Probe.Sweep UMP.Shell.TreeTransfer
variable {F X : Type} [Field F] [DecidableEq F] {m p k n h f : ℕ}
namespace Scene
variable (s : Scene F)

section
open UMP.Shell.TreeTransfer.Twins
open NR53.Transfer

section

omit [DecidableEq F] in
theorem change_level {B : Form F m} {a d : Point m → ℕ} {x : Point m}
    (agree : ∀ u, u ≠ test _ → a u = d u)
    (_row : ∀ u, B (test _) u = 0) (col : ∀ u, B u (test _) = 0)
    (h : Reach B a swap p (anchor _) n x) :
    Reach B d swap p (anchor _) n x ∧ x ≠ test _ := by
  induction h with
  | start => exact ⟨.start,by simp [anchor,test]⟩
  | @step b u v _ gu gv nz ih =>
    have e : v ≠ test _ := by intro h;subst v;exact nz (col _)
    exact ⟨.step ih.1 ((agree u ih.2).symm.trans gu) ((agree v e).symm.trans gv) nz,e⟩

omit [DecidableEq F] [Field F] in
theorem test_away {l : ℕ} (q : Fin l → Fin m) (i : Point l) (h : i ≠ test _) :
    choose q id i ≠ test _ := by
  rcases i with j|j|(_|_) <;> simp [choose,test] at h ⊢

variable {s} {a : s.V → ℕ}

omit [DecidableEq F] in
theorem Route.endpoints (agree : ∀ x, x ≠ test _ → s.a x = a x)
    {z : Trail s.m} (r : s.Route n z) :
    a z.1 = s.p+n ∧ z.1 ≠ test _ := by
  have t := (change_level agree s.row s.col r.hits).2
  exact ⟨(agree _ t).symm.trans r.grade,t⟩

omit [DecidableEq F] in
theorem Route.restricted (agree : ∀ x, x ≠ test _ → s.a x = a x)
    {z : Trail s.m} (r : s.Route n z) {l : ℕ}
    (q : Fin l → Fin s.m) (cover : ∀ i ∈ z.2, ∃ j, q j = i) :
    ∃ y, choose q id y = z.1 ∧
      Reach (s.M.submatrix (choose q id) (choose q id)) (a ∘ choose q id)
        swap s.p (anchor _) (s.p+n) y := by
  obtain ⟨y,e,z⟩ := r.sub q cover
  exact ⟨y,e,(change_level (fun i t => agree _ (test_away q i t))
    (fun _ => s.row _) (fun _ => s.col _) z).1⟩

theorem Context.grades (c : s.Context a f) {x y : s.V}
    (m : TreeBasis.tree (s.links (f-(s.h+1))) x y) : a x = f ∧ a y = f := by
  rw [c.links] at m
  have h := c.high
  obtain ⟨gx,gy,_⟩ := (Adapt.links_spec c.valid _ (by omega) |>.sub x y m)
  constructor <;> omega

end

/-! The selected lower row and upper edge give a recovery path on precisely the indicated records. Reusing a lower witness with the same port does not change the tested direction. -/
section

def floorIndex (f : ℕ) := 2*s.h+1-f-s.p
def topIndex (f : ℕ) := f-(s.h+1)
abbrev gate (f : ℕ) : Gate F := ⟨s,s.floorIndex f,s.links (s.topIndex f)⟩
def tail (f : ℕ) (x y : s.V) := Adapt.trace s.a s.h s.step (s.topIndex f) x y
def route (f : ℕ) (q : Gate.Pick s.m) := q.2.2 ++ s.tail f q.1.1 q.1.2

variable {s} {a : s.V → ℕ} {E : Type} [AddCommGroup E] [Module F E]
    {v : s.V → E} {β : E →ₗ[F] F} {z : E}

theorem Context.tail (c : s.Context a f) (x y : s.V) :
    s.tail f x y = Adapt.trace a s.h s.step (f-(s.h+1)) x y := by
  unfold Scene.tail Adapt.trace Adapt.page
  rw [c.center];rfl

theorem Context.saved_at (c : s.Context a f) {x y : s.V}
    (e : TreeBasis.tree (s.links (s.topIndex f)) x y) :
    s.saved (s.topIndex f) x y = Reel.image 0 Fin.val (s.tail f x y) := by
  rw [c.tail]
  exact c.saved _ (by have := c.high;unfold topIndex;omega) e

set_option maxHeartbeats 600000 in
theorem Context.route (c : s.Context a f) (v : s.V → E)
    {q : Gate.Pick s.m} (m : q ∈ (s.gate f).probes) :
    (s.route f q).length = f-s.p ∧
    ∀ {l : ℕ} (d : Fin l → Fin s.m), (∀ i ∈ s.route f q, ∃ j, d j = i) →
      Recovered (s.M.submatrix (choose d id) (choose d id)) (a ∘ choose d id)
        swap (anchor _) (test _) s.h s.p f (v ∘ choose d id) ((s.gate f).value v q) := by
  obtain ⟨e,r⟩ : TreeBasis.tree (s.links (f-(s.h+1))) q.1.1 q.1.2 ∧
      s.Route (2*s.h+1-f-s.p) q.2 := (s.gate f).genuine m
  have cap := c.lay.cap
  have sm := c.lay.ph
  have hi := c.high
  obtain ⟨gx,gy⟩ := c.grades e
  rw [c.links] at e
  have w := Adapt.trace_spec c.valid c.lay hi _ (by omega) e
  rw [Scene.route,c.tail]
  refine ⟨?_,?_⟩
  · rw [List.length_append,r.length,w.1]
    omega
  intro l d cover
  obtain ⟨i,eq,path⟩ := r.restricted c.agree d (fun i m => cover i (List.mem_append_left _ m))
  obtain ⟨u,v',eu,ev,h⟩ := w.2 d (fun i m => cover i (List.mem_append_right _ m))
  have p : s.p ≤ 2*s.h+1-f := by omega
  rw [Nat.add_sub_of_le p] at path
  rw [show s.h-(f-(s.h+1)) = 2*s.h+1-f by omega] at h
  rw [Recovered,ite_eq_right (not_le.mpr hi)]
  refine ⟨i,u,v',path,?_,?_,?_,?_,h,?_⟩
  · rw [Function.comp_apply,eq,(r.endpoints c.agree).1,Nat.add_sub_of_le p]
  · intro b
    subst i
    exact (r.endpoints c.agree).2 eq.symm
  · rw [Function.comp_apply,eu,gx]
  · rw [Function.comp_apply,ev,gy]
  · simp only [direction,Function.comp_apply,Matrix.submatrix_apply,eq,eu,ev]
    rfl

end

/-! A scalar functional can be tested on the numerical terminal list. Only identifications of equal ports at the actual endpoint grade matter. -/
section
variable {s} {a : s.V → ℕ} {E : Type} [AddCommGroup E] [Module F E]
    {v : s.V → E} {β : E →ₗ[F] F} {z : E}

def Compatible (s : Scene F) (a : s.V → ℕ) (f : ℕ) (w : s.V → F) :=
  ∀ x y, a x = f → a y = f → s.port x = s.port y → w x = w y

omit [DecidableEq F] in
theorem Compatible.through {w : s.V → F} (h : s.Compatible a f w) :
    ∃ b : ℕ → F, ∀ x, a x = f → w x = b (s.port x) := by
  classical
  let P := fun i => ∃ x, a x = f ∧ s.port x = i
  let b := fun i => if q : P i then w q.choose else 0
  refine ⟨b,fun x m => ?_⟩
  have q : P (s.port x) := ⟨x,m,rfl⟩
  rw [show b (s.port x) = w q.choose by simp [b,q]]
  exact h _ _ m q.choose_spec.1 q.choose_spec.2.symm

theorem Context.detect (c : s.Context a f)
    (ok : s.Compatible a f (β ∘ v))
    (path : Recovered s.M a swap (anchor _) (test _) s.h s.p f v z)
    (nz : β z ≠ 0) :
    ∃ q ∈ (s.gate f).probes, β ((s.gate f).value v q) ≠ 0 := by
  obtain ⟨u,mu,x,y,edge,rfl⟩ := (high_iff c.lay c.tight c.high).mp path
  obtain ⟨r,mr,i,j,e,h⟩ := Adapt.detect c.valid c.lay c.tight c.high mu edge nz
  have l : TreeBasis.tree (s.links (f-(s.h+1))) i j := by
    rw [c.links]
    exact .inl e
  have cap := c.lay.cap
  have ph := s.ph
  have low : s.p ≤ 2*s.h+1-f := by omega
  have front : s.seen (s.floorIndex f) r := by
    rw [← same_rows c.agree s.row s.col] at mr
    rw [seen,floorIndex,Nat.add_sub_of_le low]
    exact ((rows_iff low).mp mr).1
  obtain ⟨b,q⟩ := ok.through
  exact (s.gate f).detects (b := b) (fun i _ m => q i (c.grades m).1) front l h

end

/-! A witness is a record list and a linear combination of at most two physical columns. Its value is independent of the test functional. -/
section

abbrev Ray (F : Type) (m : ℕ) := List (Fin m) × (F × Point m) × F × Point m
abbrev Token (F : Type) := Data ℕ × (F × ℕ) × F × ℕ
abbrev Tokens (F : Type) := Data (Token F)
def emptyToken (F : Type) [Field F] : Token F := (nil 0,(0,0),0,0)
def tokenOf (v : Ray F m) : Token F :=
  (Reel.image 0 Fin.val v.1,(v.2.1.1,addr v.2.1.2),v.2.2.1,addr v.2.2.2)
def tokens (l : List (Ray F m)) := Reel.image (emptyToken F) tokenOf l

def lowRay (z : Trail m) : Ray F m := (z.2,(1,z.1),0,z.1)
def fromLow (k : ℕ) :=
  (positions s.m).filterMap (fun x => (s.front k (addr x)).map (lowRay (F := F)))

def highRay (f : ℕ) (q : Gate.Pick s.m) : Ray F s.m :=
  (s.route f q,(s.M q.2.1 q.1.1,q.1.2),-s.M q.2.1 q.1.2,q.1.1)
def fromHigh (f : ℕ) := (s.gate f).probes.map (s.highRay f)
def rays (k : ℕ) := if s.p+k ≤ s.h then s.fromLow k else s.fromHigh (s.p+k)

variable {E : Type} [AddCommGroup E] [Module F E]
def value (v : Point m → E) (t : Ray F m) :=
  t.2.1.1 • v t.2.1.2 + t.2.2.1 • v t.2.2.2

omit [DecidableEq F] in
theorem low_value (v : Point m → E) (z : Trail m) :
    value v (lowRay (F := F) z) = v z.1 := by simp [value,lowRay]

theorem high_value (v : s.V → E) (q : Gate.Pick s.m) :
    value v (s.highRay f q) = (s.gate f).value v q := by
  change s.M _ _ • v _ + (-s.M _ _) • v _ = direction s.M v q.2.1 q.1.1 q.1.2
  simp [direction,sub_eq_add_neg,highRay]

theorem capacity (k : ℕ) : (s.rays k).length ≤ 2*s.size := by
  rw [rays]
  split
  · have h : (s.fromLow k).length ≤ (positions s.m).length := List.length_filterMap_le _ _
    rw [Shell.size] at h
    unfold size
    omega
  · rw [fromHigh,List.length_map]
    exact (s.gate _).cap

def Good (a : s.V → ℕ) (k : ℕ) (v : s.V → E) (w : Ray F s.m) : Prop :=
  w.1.length = k ∧
    ∀ {l : ℕ} (d : Fin l → Fin s.m), (∀ i ∈ w.1, ∃ j, d j = i) →
      Recovered (s.M.submatrix (choose d id) (choose d id)) (a ∘ choose d id)
        swap (anchor _) (test _) s.h s.p (s.p+k) (v ∘ choose d id) (value v w)

end

end

/-! Both halves of the local search have the same output contract. Completeness is simultaneous for all test functionals on the given physical columns. -/
section

structure Endpoint (a : s.V → ℕ) (k : ℕ) : Prop where
  lay : Layout a swap (anchor _) (test _) s.h s.p (s.p+k)
  tight : Complementary (2*s.h+1) a s.M
  agree : ∀ x, x ≠ test _ → s.a x = a x

variable {s} {a : s.V → ℕ} {E : Type} [AddCommGroup E] [Module F E]
    {v : s.V → E} {β : E →ₗ[F] F} {z : E}

omit [DecidableEq F] in
theorem Endpoint.high (c : s.Endpoint a k) (h : ¬s.p+k ≤ s.h) :
    s.Context a (s.p+k) := ⟨c.lay,c.tight,c.agree,lt_of_not_ge h⟩

theorem Endpoint.good (c : s.Endpoint a k) (v : s.V → E) {w : Ray F s.m}
    (m : w ∈ s.rays k) : s.Good a k v w := by
  rw [rays] at m
  split at m
  · rename_i h
    obtain ⟨x,_,e⟩ := List.mem_filterMap.mp m
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨_,r⟩ := (s.reached _).good x _ hz
    refine ⟨r.length,?_⟩
    intro l q cover
    obtain ⟨u,eq,reach⟩ := r.restricted c.agree q cover
    rw [Recovered,ite_eq_left h]
    exact ⟨u,reach,by rw [Function.comp_apply,eq,(r.endpoints c.agree).1],
      by rw [Function.comp_apply,eq,low_value]⟩
  · rename_i h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,y⟩ := (c.high h).route v hq
    rw [Nat.add_sub_cancel_left] at x
    refine ⟨x,?_⟩
    intro l d cover
    rw [s.high_value]
    exact y d cover

theorem Endpoint.detect (c : s.Endpoint a k)
    (ok : s.Compatible a (s.p+k) (β ∘ v))
    (path : Recovered s.M a swap (anchor _) (test _) s.h s.p (s.p+k) v z)
    (nz : β z ≠ 0) :
    ∃ w ∈ s.rays k, β (value v w) ≠ 0 := by
  rw [rays]
  split
  · rename_i h
    rw [Recovered,ite_eq_left h] at path
    obtain ⟨u,r,_,rfl⟩ := path
    have hit := (change_level (fun i t => (c.agree i t).symm) s.row s.col r).1
    obtain ⟨y,m⟩ := (s.reached k).all u hit
    obtain ⟨b,_⟩ := (s.reached k).good u _ m
    exact ⟨lowRay y,List.mem_filterMap.mpr ⟨u,allPositions u,by rw [m];rfl⟩,
      by rw [low_value,b]; exact nz⟩
  · rename_i h
    obtain ⟨q,m,n⟩ := (c.high h).detect ok path nz
    exact ⟨s.highRay _ q,List.mem_map.mpr ⟨q,m,rfl⟩,by rw [s.high_value];exact n⟩

end

/-! A response uses only the terminal grade. This follows by running the correctness lemma with a pair of observations on the same search. -/
section
variable {s} {a : s.V → ℕ} {E : Type} [AddCommGroup E] [Module F E]
    {w : Ray F s.m}

theorem Endpoint.equal (b : s.Endpoint a k) (m : w ∈ s.rays k)
    {v u : s.V → E} (e : ∀ i, a i = s.p+k → v i = u i) :
    value v w = value u w := by
  let z := fun i => (v i,u i)
  have q := (b.good z m).2 (l := s.m) id (fun _ _ => ⟨_,rfl⟩)
  have f : (value z w).1 = (value z w).2 := by
    rw [Recovered] at q
    split at q
    · obtain ⟨i,_,t,h⟩ := q
      rw [← h]
      exact e _ t
    · obtain ⟨_,i,j,_,_,_,g,l,_,h⟩ := q
      rw [← h]
      simp only [direction,Function.comp_apply,z,Prod.fst_sub,Prod.snd_sub,
        Prod.smul_fst,Prod.smul_snd,e _ g,e _ l]
  exact f

end

end Scene

end NR53.Shell
