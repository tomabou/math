import WLMI.Scaling.WarmReturn

/-! # Minimum crossing search with three ports per vertex

All three receive ports disappear on settling the vertex. One transmit
site then replaces them. This interface is used for two different graphs.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Three
open Function Near Conga LV
variable {K : Type} [Field K] {n d h k l N b : ℕ} {i j : Fin n} {s t : Key}

abbrev Port (n : ℕ) := Fin (n+n+n)
def left (i : Fin n) : Port n := Fin.castAdd n (Fin.castAdd n i)
def mid (i : Fin n) : Port n := Fin.castAdd n (Fin.natAdd n i)
def right (i : Fin n) : Port n := Fin.natAdd (n+n) i

def parent (e : Port n) : Fin n :=
  Sum.elim (fun j => (Flag.untag j).1) id
    ((finSumFinEquiv (m := n+n) (n := n)).symm e)

@[simp] theorem parent_left (j : Fin n) : parent (left j) = j := by
  simp only [parent,left,Flag.untag,finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl]

@[simp] theorem parent_mid (j : Fin n) : parent (mid j) = j := by
  simp only [parent,mid,Flag.untag,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,Sum.elim_inl,Sum.elim_inr]

@[simp] theorem parent_right (j : Fin n) : parent (right j) = j := by
  simp [parent,right]

theorem ports (e : Port n) :
    e = left (parent e) ∨ e = mid (parent e) ∨ e = right (parent e) := by
  obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := n+n) (n := n)).surjective e
  cases a with
  | inl a =>
    obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := n) (n := n)).surjective a
    cases a with
    | inl i => exact Or.inl (show left i = left (parent (left i)) by rw [parent_left])
    | inr i => exact .inr (.inl (show mid i = mid (parent (mid i)) by rw [parent_mid]))
  | inr i => exact .inr (.inr (show right i = right (parent (right i)) by rw [parent_right]))

abbrev Dists (n : ℕ) := Fin n → Option Key
abbrev Result (n : ℕ) := Dists n × Option Key
abbrev Net (K : Type) (n d : ℕ) :=
  Cloud K d (n+n+n) × Cloud K d n × Cloud K d n × Flags n
abbrev Point (K : Type) (n d : ℕ) := Red K (Fin n) d
abbrev Bank (K : Type) (n d k : ℕ) := Conga.Queue K (Fin n) d (n+n+n) k
abbrev Edit (K : Type) (n d : ℕ) := Event K (Fin n) d (n+n+n)
abbrev Win (K : Type) (n d : ℕ) := Hit K (Fin n) d (n+n+n)
def blank (n : ℕ) : Dists n := fun _ => none
def mask (D : Dists n) (e : Port n) := (D (parent e)).isNone
def remain (D : Dists n) := (Finset.univ.filter fun i => D i = none).card
def settle (D : Dists n) (j : Fin n) (s : Key) := update D j (some s)

theorem less {D : Dists n} (hj : D j = none) (s : Key) :
    remain (settle D j s)+1 = remain D := by
  let A := Finset.univ.filter fun i => D i = none
  have he : (Finset.univ.filter fun i => settle D j s i = none) = A.erase j := by
    ext i
    simp only [A,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases h : i = j <;> simp [settle,h]
  have hj' : j ∈ A := by simp [A,hj]
  unfold remain
  rw [he,Finset.card_erase_add_one hj']

theorem drop_eq (D : Dists n) (j : Fin n) (s : Key) :
    drop (drop (drop (mask D) (left j)) (mid j)) (right j) = mask (settle D j s) := by
  funext e
  by_cases h : parent e = j
  · have hp := ports e
    rw [h] at hp
    have he : drop (drop (drop (mask D) (left j)) (mid j)) (right j) e = false := by
      simp only [drop,update_apply]
      rcases hp with h|h|h <;> simp [h]
    rw [he]; simp [mask,settle,h]
  · have h₁ : e ≠ left j := fun he => h (by rw [he,parent_left])
    have h₂ : e ≠ mid j := fun he => h (by rw [he,parent_mid])
    have h₃ : e ≠ right j := fun he => h (by rw [he,parent_right])
    simp [drop,h₁,h₂,h₃,mask,settle,h]

def root (m : Net K n d) (i : Fin n) : Point K n d := (m.2.1 i,i)
def offer (m : Net K n d) (i : Fin n) (s : Key) : Point K n d :=
  ((s+(m.2.2.1 i).1,(m.2.2.1 i).2),i)

def active (m : Net K n d) (D : Dists n) (x : Point K n d) :=
  (∃ i, root m i = x) ∨ (∃ i s, D i = some s ∧ offer m i s = x)

def Reach (m : Net K n d) (D : Dists n) (j : Fin n) (t : Key) :=
  ∃ x e, active m D x ∧ parent e = j ∧ D j = none ∧
    x.1.2 ⬝ᵥ (m.1 e).2 ≠ 0 ∧ t = cost m.1 x e

def First (m : Net K n d) (D : Dists n) (j : Fin n) (t : Key) :=
  Reach m D j t ∧ ∀ i s, Reach m D i s → t ≤ s

structure Laws (m : Net K n d) (I : Dists n → Prop) (Q : Result n → Prop) : Prop where
  initial : I (blank n)
  empty : ∀ {D}, I D → (∀ i s, ¬ Reach m D i s) → Q (D,none)
  halt : ∀ {D j t}, I D → First m D j t → m.2.2.2 j = true → Q (D,some t)
  next : ∀ {D j t}, I D → First m D j t → m.2.2.2 j = false → I (settle D j t)

variable {m : Net K n d} {D : Dists n} {B : Bank K n d k}

theorem Reach.fresh (h : Reach m D j t) : D j = none := by
  obtain ⟨_,_,_,_,h,_⟩ := h; exact h

theorem active_eq (m : Net K n d) (hj : D j = none) (s : Key) :
    active m (settle D j s) = includes (active m D) (some (offer m j s)) := by
  ext x
  constructor
  · rintro (h|⟨i,t,h,he⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hi : i = j
      · subst i; simp [settle] at h; subst t; exact .inr (congrArg some he)
      · exact .inl (.inr ⟨i,t,by simpa [settle,hi] using h,he⟩)
  · rintro ((h|⟨i,t,h,he⟩)|h)
    · exact .inl h
    · have hn : i ≠ j := by rintro rfl; rw [hj] at h; contradiction
      exact .inr ⟨i,t,by simp [settle,hn,h],he⟩
    · exact .inr ⟨j,s,by simp [settle],Option.some.inj h⟩

def Live (m : Net K n d) (D : Dists n) (B : Bank K n d k) :=
  Ready m.1 (mask D) (active m D) k (k+1) B ∧ Conga.mass k (k+1) B + 3*remain D < 2^k

variable [DecidableEq K] (T : Tour K (Fin n) d (n+n+n) h)

theorem Live.le (g : Live m D B) (h : Reach m D j t) :
    ∃ u, best T k (k+1) B = some u ∧ u.1 ≤ t := by
  obtain ⟨x,e,hx,rfl,hj,he,rfl⟩ := h
  exact Protects.best_le T (g.1.2 x hx e ⟨by simp [mask,hj],he⟩)

theorem Live.first (g : Live m D B) {u : Win K n d}
    (he : best T k (k+1) B = some u) :
    First m D (parent u.2.2) u.1 := by
  obtain ⟨hx,⟨hv,hd⟩,ht⟩ := Sound.best_mem T g.1.1 he
  refine ⟨⟨u.2.1,u.2.2,hx,rfl,by simpa [mask] using hv,hd,ht⟩,?_⟩
  intro i t h'
  obtain ⟨v,hv,hv'⟩ := g.le T h'
  rw [he,Option.some.injEq] at hv; subst v; exact hv'

end WLMI.Three
end

/-! # Initializing the crossing index -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Three
open Function Near Conga LV
variable {K : Type} [Field K] {n d h k l N b : ℕ} {i j : Fin n} {s t : Key}

open Model Model.Build
variable [DecidableEq K]

def give (m : Net K n d) (i : Fin n) : Edit K n d := (Option.some (root m i),none)
def giveCode : Build K (fun z : Net K n d × Fin n => give z.1 z.2) 100 := by
  apply Build.limit
  · unfold give root; scalar
  · omega

def seed (k : ℕ) (m : Net K n d) (is : List (Fin n)) : Bank K n d k :=
  is.foldr (fun i B => event (m.1) (openSet (n+n+n)) k B (give m i))
    (Conga.empty k (k+1))

def started (m : Net K n d) (is : List (Fin n)) (x : Point K n d) :=
  ∃ i ∈ is, (give m i).1 = Option.some x

omit [DecidableEq K] in
theorem seed_ok (m : Net K n d) (is : List (Fin n)) (hk : is.length < 2^k) :
    Ready (m.1) (openSet (n+n+n)) (started m is)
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
theorem start (m : Net K n d) (hk : 4*n < 2^k) :
    Live m (blank n) (seed k m (List.finRange n)) := by
  obtain ⟨ha,hb⟩ := seed_ok (k := k) m (List.finRange n) (by simp; omega)
  have h₁ : mask (blank n) = openSet (n+n+n) := rfl
  have h₂ : active m (blank n) = started m (List.finRange n) := by
    ext x; simp [active,blank,started,give]
  refine ⟨by rw [h₁,h₂]; exact ha,?_⟩
  rw [hb]
  simp [remain,blank]; omega

abbrev Kit (K : Type) [Field K] [DecidableEq K] (n d N h l : ℕ) :=
  Device K (Fin n) d (n+n+n) N h l

abbrev Raw (K : Type) (n d N l : ℕ) := Net K n d × Bits N l
variable (J : Kit K n d N h l)

def spawnFee (d n k h l : ℕ) :=
  150+5*k+(n+n+n)*(2*unitFee d h l+6)

def blankCode (k : ℕ) : Build K (fun z : Raw K n d N l =>
    Conga.encode J k (z.1.1) (openSet (n+n+n))
      (Conga.empty k (k+1)) z.2) (spawnFee d n k h l) := by
  apply Build.limit
  · exact (pair (atom .snd)
      (pair (atom .fst).proj₁ (table (atom .yes)))).seq (spawn J k)
  · unfold spawnFee; ring_nf; omega

variable (P : Inserter J k (k+1))

abbrev SeedArg (k : ℕ) := Raw K n d N l × Fin n × Conga.Set J k
def addOne : Cmd K (SeedArg J k) (Conga.Set J k) :=
  .seq (.pair (.seq (.atom .snd) (.atom .snd))
    (.seq (.pair (.seq (.atom .fst) (.atom .fst)) (.seq (.atom .snd) (.atom .fst)))
      giveCode.program)) (operation J P)

def build : Cmd K (Raw K n d N l) (Conga.Set J k) :=
  .fold n (blankCode J k).program (addOne J P)

def perRow (d h l k : ℕ) := 300+90*d+rate d h l k

def beginFee (d n k h l : ℕ) := 1+spawnFee d n k h l+n*perRow d h l k

theorem build_aux (m : Net K n d) (is : List (Fin n)) :
    Likely (fun w : Bits N l =>
      let g := m.1
      let out := foldRun (fun i B => (addOne J P).run ((m,w),i,B))
        ((blankCode J k).program.run (m,w)) is
      out.1 = Conga.encode J k g (openSet (n+n+n)) (seed k m is) w ∧
        out.2+credit d h l k (seed k m is) ≤
          spawnFee d n k h l+is.length*perRow d h l k) (is.length*danger (n+n+n) N) := by
  induction is with
  | nil =>
    apply certain
    intro w
    obtain ⟨ha,hb⟩ := (blankCode J k).spec (m,w)
    refine ⟨ha,?_⟩
    simp only [seed,foldRun,List.foldr_nil,credit,(empty_mass _ _).2,zero_mul,
      List.length_nil,add_zero]
    exact hb
  | cons i is ih =>
    rw [List.length_cons,Nat.succ_mul _ (danger (n+n+n) N)]
    let g := m.1
    let v := openSet (n+n+n)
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

theorem build_ok (m : Net K n d) :
    Likely (fun w : Bits N l =>
      let g := m.1
      let B := seed k m (List.finRange n)
      let out := (build J P).run (m,w)
      out.1 = Conga.encode J k g (openSet (n+n+n)) B w ∧
      out.2+credit d h l k B ≤ beginFee d n k h l) (n*danger (n+n+n) N) := by
  have hh := build_aux J P m (List.finRange n)
  simp only [List.length_finRange] at hh
  apply hh.map
  intro w hw
  refine ⟨hw.1,?_⟩
  dsimp only [build,Cmd.run,addCost,beginFee]
  rw [Nat.add_assoc,Nat.add_assoc 1 (spawnFee d n k h l)]
  exact Nat.add_le_add_left hw.2 _

end WLMI.Three
end

/-! # Three deletions, one of them accompanied by an insertion -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Three
open Function Near Conga LV
variable {K : Type} [Field K] {n d h k l N b : ℕ} {i j : Fin n} {s t : Key}
variable {m : Net K n d} {D : Dists n} {B : Bank K n d k}

abbrev Trio (K : Type) (n d : ℕ) := Edit K n d × Edit K n d × Edit K n d

def changes (m : Net K n d) (j : Fin n) (s : Key) : Trio K n d :=
  ((some (offer m j s), some (left j)),(none,some (mid j)),none,some (right j))

def revise (m : Net K n d) (D : Dists n) (B : Bank K n d k) (j : Fin n) (s : Key) :=
  let a := changes m j s
  let v := mask D
  let v₁ := restrict v a.1.2
  let v₂ := restrict v₁ a.2.1.2
  event m.1 v₂ k (event m.1 v₁ k (event m.1 v k B a.1) a.2.1) a.2.2

theorem Live.next (g : Live m D B) (hj : D j = none) (s : Key) :
    Live m (settle D j s) (revise m D B j s) := by
  let a := changes m j s
  have hr := less hj s
  have ht := g.2
  obtain ⟨ha,ht₁⟩ := event_ok a.1 g.1 (by omega)
  obtain ⟨hb,ht₂⟩ := event_ok a.2.1 ha (by omega)
  obtain ⟨hc,ht₃⟩ := event_ok a.2.2 hb (by omega)
  refine ⟨?_,?_⟩
  · rw [← drop_eq D j s,active_eq m hj s]
    have he (R : Point K n d → Prop) : includes R none = R := by
      ext; simp [includes]
    change Ready m.1 _ (includes (includes _ none) none) _ _ _ at hc
    rw [he,he] at hc; exact hc
  · unfold revise
    dsimp only [a] at ht₁ ht₂ ht₃ ⊢
    omega

open Model
variable [DecidableEq K] (J : Kit K n d N h l) (P : Inserter J k (k+1))

def trio : Cmd K (Conga.Set J k × Trio K n d) (Conga.Set J k) :=
  .seq (.pair (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))) (operation J P))
    (.seq (.atom .snd) (.atom .snd)))
    (.seq (.pair (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))) (operation J P))
      (.seq (.atom .snd) (.atom .snd))) (operation J P))

def trioFee (d h l k : ℕ) := 50 + 3*rate d h l k
def trioRisk (n N : ℕ) := danger (n+n+n) N + danger (n+n+n) N + danger (n+n+n) N

theorem trio_ok (m : Net K n d) (D : Dists n) (B : Bank K n d k) (j : Fin n) (s : Key) :
    Likely (fun w : Bits N l =>
      let out := (trio J P).run (encode J k m.1 (mask D) B w,changes m j s)
      let B' := revise m D B j s
      out.1 = encode J k m.1 (mask (settle D j s)) B' w ∧
        out.2+credit d h l k B' ≤ trioFee d h l k+credit d h l k B) (trioRisk n N) := by
  let a := changes m j s
  let v := mask D
  let v₁ := restrict v a.1.2
  let v₂ := restrict v₁ a.2.1.2
  let B₁ := event m.1 v k B a.1
  let B₂ := event m.1 v₁ k B₁ a.2.1
  have ha := operation_ok J P m.1 v B a.1
  have hb := operation_ok J P m.1 v₁ B₁ a.2.1
  have hc := operation_ok J P m.1 v₂ B₂ a.2.2
  apply ((ha.and hb).and hc).map
  rintro w ⟨⟨⟨he,ht⟩,⟨he',ht'⟩⟩,⟨he'',ht''⟩⟩
  simp only [trio,Cmd.run,addCost,Atom.ticks]
  rw [he,he',he'']
  constructor
  · rw [← drop_eq D j s]; rfl
  · dsimp only [trioFee,revise,a,B₂,B₁,v₂,v₁,v] at ht ht' ht'' ⊢
    omega

end WLMI.Three
end

/-! # Program for the minimum, stopping test and price updates -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Three
open Function Near Conga LV
variable {K : Type} [Field K] {n d h k l N b : ℕ} {i j : Fin n} {s t : Key}
variable {m : Net K n d} {D : Dists n} {B : Bank K n d k}
open Model Model.Build
abbrev Book (K : Type) [Field K] [DecidableEq K] (n h : ℕ) :=
  Buffer.Store K (Option Key) n (100*(h+1)*n) (100*(h+1))
variable [DecidableEq K] (J : Kit K n d N h l) (P : Inserter J k (k+1))

def parentCode : Build K (@parent n) 60 := by
  apply Build.limit
  · apply (casesS (K := K)
      (p := fun i : Port n => (finSumFinEquiv (m := n+n) (n := n)).symm i)
      (f := fun _ j => (Flag.untag j).1) (g := fun _ j => j)
      (atom .separate) ((atom .snd).seq colorUntag).proj₁ (atom .snd)).equal
    intro i; unfold parent; cases (finSumFinEquiv (m := n+n) (n := n)).symm i <;> rfl
  · decide

def editCode : Build K (fun z : Net K n d × Fin n × Key => changes z.1 z.2.1 z.2.2) 250 := by
  apply Build.limit
  · unfold changes offer Three.left Three.mid Three.right
    apply pair
    · apply pair
      · scalar
      · apply Build.some; apply Reduce.frontCode; apply Reduce.frontCode; scalar
    · apply pair
      · apply pair
        · scalar
        · apply Build.some; apply Reduce.frontCode; apply Reduce.backCode; scalar
      · apply pair
        · scalar
        · apply Build.some; apply Reduce.backCode; scalar
  · omega

abbrev Choice (n : ℕ) := (Fin n × Key) ⊕ Option Key
def act (m : Net K n d) (i : Fin n) (s : Key) : Choice n :=
  if m.2.2.2 i then .inr (Option.some s) else .inl (i,s)

def choose (m : Net K n d) (u : Option (Win K n d)) : Choice n :=
  match u with
  | none => .inr none
  | Option.some w => act m (parent w.2.2) w.1

def actCode : Build K (fun z : Net K n d × Fin n × Key => act z.1 z.2.1 z.2.2) 100 := by
  apply Build.limit
  · unfold act
    apply Build.branch <;> scalar
  · omega

def chooseCode : Build K (fun z : Net K n d × Option (Win K n d) => choose z.1 z.2) 250 := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Net K n d × Option (Win K n d) => z.2)
      (f := fun _ => Sum.inr none)
      (g := fun z w => act z.1 (parent w.2.2) w.1) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · exact (pair (atom .fst).proj₁ (pair ((atom .snd).proj₂.proj₂.seq parentCode)
        (atom .snd).proj₁)).seq actCode
    · intro z; cases he : z.2 <;> simp [choose]
  · omega

variable (A : Book K n h)
abbrev State (k : ℕ) := A.Data × Conga.Set J k
abbrev Ctx (k : ℕ) := Raw K n d N l × State J A k

def readFee (k : ℕ) := 400+200*k
def readCode (k : ℕ) : Build K (fun z : Ctx J A k =>
    choose z.1.1 (Conga.pick J k (k+1) z.2.2.2)) (readFee k) := by
  apply Build.limit
  · exact (pair (atom .fst).proj₁ ((atom .snd).proj₂.seq (lookup J k))).seq chooseCode
  · unfold readFee; omega

def updateFee (h : ℕ) := 400+100*(h+1)
def updateCode (k : ℕ) : Build K (fun z : Ctx J A k × Fin n × Key =>
    (A.set z.1.2.1 z.2.1 (Option.some z.2.2),z.1.2.2,changes z.1.1.1 z.2.1 z.2.2))
    (updateFee h) := by
  apply Build.limit
  · apply pair
    · exact (pair (atom .fst).proj₂.proj₁
        (pair (atom .snd).proj₁ (Build.some (atom .snd).proj₂))).seq A.change
    · exact pair (atom .fst).proj₂.proj₂ ((pair (atom .fst).proj₁.proj₁ (atom .snd)).seq editCode)
  · unfold updateFee; omega

def finalFee (n h : ℕ) := 40+n*(100*(h+1)+3)
def doneCode (k : ℕ) : Build K (fun z : Ctx J A k × Option Key =>
    (A.get z.1.2.1,z.2)) (finalFee n h) := by
  apply Build.limit
  · exact pair ((atom .fst).proj₂.proj₁.seq A.unload) (atom .snd)
  · unfold finalFee; omega

def step : Cmd K (Ctx J A k) (State J A k ⊕ Result n) :=
  .sum (readCode J A k).program
    (.seq (updateCode J A k).program
      (.seq (.pair (.atom .fst) (.seq (.atom .snd) (trio J P))) (.atom .left)))
    (.seq (doneCode J A k).program (.atom .right))

def fee (d h l k : ℕ) := 40+readFee k+updateFee h+trioFee d h l k

def state (m : Net K n d) (D : Dists n) (B : Bank K n d k) (w : Bits N l) : State J A k :=
  (A.load D,encode J k m.1 (mask D) B w)

theorem read_ok (m : Net K n d) (w : Bits N l) :
    let out := (readCode J A k).program.run ((m,w),state J A m D B w)
    out.1 = choose m (best J.T k (k+1) B) ∧ out.2 ≤ readFee k := by
  obtain ⟨ha,hb⟩ := (readCode J A k).spec ((m,w),state J A m D B w)
  simp only [state,encode,pick_ok] at ha
  exact ⟨ha,hb⟩

theorem go (m : Net K n d) (he : choose m (best J.T k (k+1) B) = Sum.inl (j,s))
    (D : Dists n) :
    Likely (fun w : Bits N l =>
      let B' := revise m D B j s
      let out := (step J P A).run ((m,w),state J A m D B w)
      out.1 = Sum.inl (state J A m (settle D j s) B' w) ∧
      out.2+3+credit d h l k B' ≤ fee d h l k+credit d h l k B) (trioRisk n N) := by
  apply (trio_ok J P m D B j s).map
  intro w hw
  obtain ⟨ha,hb⟩ := read_ok (B := B) (D := D) J A m w
  obtain ⟨hc,hd⟩ := (updateCode J A k).spec (((m,w),state J A m D B w),j,s)
  simp only [step,Cmd.run,addCost,Atom.ticks,ha,he,hc]
  refine ⟨by simp only [state,A.write,hw.1,settle],?_⟩
  have ht := hw.2
  dsimp only [state,fee] at hb hd ⊢
  omega

theorem stop (m : Net K n d) (w : Bits N l) {q : Option Key}
    (he : choose m (best J.T k (k+1) B) = Sum.inr q) (D : Dists n) :
    let out := (step J P A).run ((m,w),state J A m D B w)
    out.1 = Sum.inr (D,q) ∧ out.2+3 ≤ fee d h l k + finalFee n h := by
  obtain ⟨ha,hb⟩ := read_ok (B := B) (D := D) J A m w
  obtain ⟨hc,hd⟩ := (doneCode J A k).spec (((m,w),state J A m D B w),q)
  simp only [step,Cmd.run,addCost,Atom.ticks,ha,he,hc]
  refine ⟨by simp only [state,A.read_all],?_⟩
  unfold fee; omega

end WLMI.Three
end
