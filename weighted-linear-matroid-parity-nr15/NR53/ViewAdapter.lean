import NR53.ViewLight
import NR53.SwingEntry

/-! Only four scalar arrays need to survive a ranked scan. The matrix handle is regenerated from the physical frame in the next block. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}

section
open Scope
variable {y : Drive F} {x : Cabinet F} {z : Carried F} {v : Held.Frame F} {r : ℕ}

abbrev Pocket (F : Type) := Mem F × Mem (Card F) × Mem ℕ × Mem ℕ

def keep (z : Carried F) : Pocket F :=
  (z.1.1.1.2.2.2,z.1.1.2.2.2,z.2.1.2.2.1,z.2.2)

def pocketSeal (F : Type) [Field F] : Seal F (Pocket F) :=
  .pair (.vec (.fld 0)) (.pair
    (.vec (.pair (.pair (.nat 0) (.pair (.nat 0) (.bit false)))
       (.pair (.nat 0) (.pair (.nat 0) (.fld 0)))))
    (.pair (.vec (.nat 0)) (.vec (.nat 0))))

def saveFour (n : ℕ) (z : Carried F) := (pocketSeal F).copy n (keep z)

theorem pocket_charge (F : Type) [Field F] (n : ℕ) :
    (pocketSeal F).charge n ≤ 17*(n+1) := by
  simp only [pocketSeal,Seal.charge,Cell.size];omega

theorem save_eq (n : ℕ) (z : Carried F) :
    saveFour n z =
    (tab 0 n (keep z).1,tab (zeroCard 0) n (keep z).2.1,
      tab 0 n (keep z).2.2.1,tab 0 n (keep z).2.2.2) := rfl

theorem fixed_keep : Fixed F (keep (F:=F)) := by
  have p := Fixed.var (F:=F) (X:=Carried F)
  exact p.fst.fst.fst.snd.snd.snd.pair (p.fst.fst.snd.snd.snd.pair
    (p.snd.fst.snd.snd.fst.pair p.snd.snd))

abbrev Dock (F : Type) := Scope.Plate F × Mem F

def dock (y : Drive F) (v : Held.Frame F) : Dock F :=
  (Scope.plate y v,(litData y).2.2.2)

def loadDesk (a : Dock F) (B : Grid F) : Data F := (a.1.2.1,a.1.2.2.2,B,a.2)

def recover (a : Dock F) (B : Grid F) (β : ℕ) (s : Pocket F) : Carried F :=
  let d : Data F := (a.1.2.1,a.1.2.2.2,B,s.1)
  let u : Front.Desk F := (fun _ => (false,0,0),fun _ => 0,s.2.1)
  (((d,u),a.1.2.1.2,a.1.2.1.1,β),
    ((fun _ => false),(fun _ => 0),s.2.2.1,fun _ => 0),s.2.2.2)

def reloaded (x : Cabinet F) (n : ℕ) (v : Held.Frame F) (s : Pocket F) : Carried F :=
  recover (dock x.1.1 v) (litData x.1.1).2.2.1 (logFactor n) s

end

/-! Reloading recreates the normalized configuration exactly. Rank and parent correctness only use valid indices, so the copied tails are immaterial. -/
section
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}

theorem twice_tab (u : X) (k : ℕ) (v : Mem X) :
    tab u k (tab u k v) = tab u k v := by
  funext i
  by_cases h : i < k <;> simp [tab,h]

theorem restore_map (a : x.1.1.1.1.1.1 = n) (e : z.1 = setup x n (logFactor n))
    (v : Held.Frame F) :
    (reloaded x n v (saveFour n z)).1 = setup x n (logFactor n) := by
  rw [save_eq]
  let y := steer (litData x.1.1)
  have p : (keep z).1 = tab 0 n (chosenNorm y (votes y)) := by
    unfold keep;rw [e,← a];rfl
  have q : (keep z).2.1 = tab (zeroCard 0) n (pinCard y (votes y)) := by
    unfold keep;rw [e,← a];rfl
  rw [p,q,twice_tab,twice_tab,← a]
  rfl

theorem resumed (h : w.Initialized ρ base z) (v : Held.Frame F) :
    w.Initialized ρ base (reloaded x n v (saveFour n z)) := by
  refine ⟨restore_map w.state.root.data.length h.map v,h.inj,h.rank,?_,h.time,?_,?_⟩
  · intro i e
    change tab 0 n z.2.1.2.2.1 i.val = _ ∧ _
    rw [tab_in _ _ i.isLt]
    exact h.index i e
  · intro i k a b c
    change tab 0 n z.2.2 i.val ≠ 0 → w.ParentCode ρ k i (tab 0 n z.2.2 i.val)
    rw [tab_in _ _ i.isLt]
    exact h.memo.saved i k a b c
  · intro i k a b c f
    obtain ⟨j,l,r,q,y⟩ := h.memo.largest i k a b c f
    refine ⟨j,l,r,q,?_⟩
    change tab 0 n z.2.2 j.val ≠ 0
    rw [tab_in _ _ j.isLt]
    exact y

end

/-! Compile a program that uses one or more virtual matrices. Both shuffling and copying are charged inside the scope. The bound is uniform in the matrix dimensions, list width, and number of steps taken by the program. -/
section
open Scope
variable {y : Drive F} {x : Cabinet F} {z : Carried F} {v : Held.Frame F} {r : ℕ}

abbrev SceneArg (X : Type) := (X × ℕ) × ℕ

def Accessible (F : Type) [Field F] [DecidableEq F] (g : ℕ → X → Sheets F) :=
  Wire F (fun w (a : X × ℕ × ℕ × ℕ) => g w a.1 a.2.1 a.2.2.1 a.2.2.2)

def Wraps (p : Code F Y (Carried F)) (g : ℕ → X → Sheets F) (f : X × Sheets F → Y)
    (q : Code F (SceneArg X) (Pocket F)) (C : ℕ) :=
  ∀ {a w n z t}, Returns p (f (a,g w a)) z t →
    ∃ k, Returns q ((a,w),n) (saveFour n z) k ∧ k ≤ C*(w+1)*(t+(n+1))

theorem wrap {g : ℕ → X → Sheets F} {f : X × Sheets F → Y}
    (p : Code F Y (Carried F)) (u : Accessible F g) (v : Fixed F f) :
    ∃ (q : Code F (SceneArg X) (Pocket F)) (C : ℕ), Wraps p g f q C := by
  obtain ⟨a,A,e⟩ := u
  obtain ⟨B,b,l⟩ := v
  obtain ⟨D,d,y⟩ := fixed_keep (F:=F)
  refine ⟨.scope a (pocketSeal F) (.seq b (.seq p d)),(A+1)*(B+D+18),?_⟩
  intro x w n z t h
  let j := (x,sheets a w x)
  have e₁ : sheets a w x = g w x := by
    funext k i j; exact congrFun (e w).1 (x,k,i,j)
  have r : Returns (.seq b (.seq p d)) j (keep z)
      ((b.run j).2+(t+(d.run z).2)) := by
    unfold Returns at *
    have r : (b.run j).1 = f (x,g w x) := (l j).1.trans (by rw [← e₁])
    simp only [Code.run,r,h,(y z).1]
  obtain ⟨m,c,s⟩ := scope_bound a (pocketSeal F) n r
  refine ⟨m,c,s.trans ?_⟩
  have g₁ : 1+a.charge w ≤ (A+1)*(w+1) := by
    rw [add_mul,one_mul];have := (e w).2;omega
  have g₂ : (b.run j).2 + (t+(d.run z).2) + (pocketSeal F).charge n ≤
      (B+D+18)*(t+(n+1)) := by
    have l₁ : (b.run j).2 ≤ B := (l j).2
    have l₂ : (d.run z).2 ≤ D := (y z).2
    have l₃ := pocket_charge F n
    simp only [mul_add,mul_one,add_mul];omega
  exact (Nat.mul_le_mul g₂ g₁).trans_eq (by ring)

/-! Build a scan input from a pair of physical snapshots. Apart from scalar metadata, the outgoing pocket is the only data from the preceding scan. -/
abbrev Tops (F : Type) := Mem (ℕ × F)
abbrev PageArg (F : Type) := Dock F × Dock F × Tops F × ℕ
abbrev BatchArg (F : Type) := (PageArg F × ℕ × Mem ℕ × Alarm.Record) × Pocket F
abbrev InitArg (F : Type) := Dock F × ℕ

def openGrid (r : ℕ) (a : InitArg F) : Sheets F := fun _ => shine r a.1.1

def grids (r : ℕ) (a : BatchArg F) : Sheets F := fun k i j =>
  if k = 0 then shine r a.1.1.1.1 i j else shine r a.1.1.2.1.1 i j

theorem open_wire : Accessible F (openGrid (F:=F)) := by
  have u := Wire.var (F:=F) (X:=InitArg F × ℕ × ℕ × ℕ)
  exact wire_shine u.fst.fst.fst u.snd.snd.fst u.snd.snd.snd

theorem grids_wire : Accessible F (grids (F:=F)) := by
  have u := Wire.var (F:=F) (X:=BatchArg F × ℕ × ℕ × ℕ)
  have b := u.fst.fst.fst
  have i := u.snd.snd.fst
  have j := u.snd.snd.snd
  exact (u.snd.fst.eq (.num 0)).test (wire_shine b.fst.fst i j)
    (wire_shine b.snd.fst.fst i j)

theorem fixed_load {a : X → Dock F} {b : X → Grid F}
    (h : Fixed F a) (q : Fixed F b) : Fixed F (fun x => loadDesk (a x) (b x)) :=
  h.fst.snd.fst.pair (h.fst.snd.snd.snd.pair (q.pair h.snd))

theorem fixed_recover {a : X → Dock F} {b : X → Grid F} {k : X → ℕ} {s : X → Pocket F}
    (h : Fixed F a) (q : Fixed F b) (u : Fixed F k) (m : Fixed F s) :
    Fixed F (fun x => recover (a x) (b x) (k x) (s x)) := by
  have j := h.fst.snd.fst
  have g := j.pair (h.fst.snd.snd.snd.pair (q.pair m.fst))
  have i := Fixed.num (F:=F) (X:=X) 0
  have v := Fixed.bit (F:=F) (X:=X) false
  have z := (v.pair (i.pair (.lit 0))).empty.pair (i.empty.pair m.snd.fst)
  have a := v.empty.pair (i.empty.pair (m.snd.snd.fst.pair i.empty))
  exact ((g.pair z).pair (j.snd.pair (j.fst.pair u))).pair (a.pair m.snd.snd.snd)

def initialUse (a : InitArg F × Sheets F) := (loadDesk a.1.1 (a.2 0),a.1.2)

theorem fixed_initialUse : Fixed F (initialUse (F:=F)) := by
  have h := Fixed.var (F:=F) (X:=InitArg F × Sheets F)
  exact (fixed_load h.fst.fst (h.snd.get (.num 0))).pair h.fst.snd

/-! The lane needs only a remaining length and a coefficient per axis. Embed these two values into its existing input format using blank defaults for unused fields. No former matrices are supplied. -/
def shortTop (a : ℕ × F) : Pile F :=
  (a.1,0,fun _ => (0,0,a.2,((0,0),(fun _ => 0),(fun _ _ => 0),fun _ => 0),0,0,0))

def shortPile (t : Tops F) (n : ℕ) : Mem (Pile F) :=
  tab (blankPile F) n (fun i => shortTop (t i))

def topValues (x : Cabinet F) : Tops F := fun i =>
  ((x.2 i).1,(Pile.top (x.2 i)).2.2.1)

theorem fixed_short {a : X → ℕ × F} (h : Fixed F a) :
    Fixed F (fun x => shortTop (a x)) := by
  have q := Fixed.num (X:=X) (F:=F) 0
  have l := Fixed.lit (X:=X) (0:F)
  have d := (q.pair q).pair (q.empty.pair (l.empty.empty.pair l.empty))
  have g := q.pair (q.pair l)
  exact h.fst.pair (q.pair ((q.pair (q.pair (h.snd.pair (d.pair g)))).empty))

abbrev WorkArg (F : Type) := BatchArg F × Sheets F
def popSize (a : WorkArg F) := a.1.1.1.1.1.2.1.1

def wireUp (a : WorkArg F) (b : Mem (Pile F)) : SwingInput F :=
  let h := a.1.1.1
  let p := a.1.1.2
  let z := recover h.1 (a.2 0) p.1 a.1.2
  ((z.1,loadDesk h.2.1 (a.2 1),p.2.1,h.2.1.1.2.2.1,b,h.2.2.2),p.2.2,z.2)

def expandStep (a : WorkArg F) : SwingInput F :=
  wireUp a (shortPile a.1.1.1.2.2.1 (popSize a))

theorem fixed_wireUp :
    Fixed F (fun x : WorkArg F × Mem (Pile F) => wireUp x.1 x.2) := by
  have h := Fixed.var (F:=F) (X:=WorkArg F × Mem (Pile F))
  have a := h.fst.fst.fst.fst
  have p := h.fst.fst.fst.snd
  have u := h.fst.snd
  have z := fixed_recover a.fst (u.get (.num 0)) p.fst h.fst.fst.snd
  have d := fixed_load a.snd.fst (u.get (.num 1))
  have t := a.snd.fst.fst.snd.snd.fst.pair (h.snd.pair a.snd.snd.snd)
  exact (z.fst.pair (d.pair (p.snd.fst.pair t))).pair (p.snd.snd.pair z.snd)

theorem expand_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (WorkArg F) (SwingInput F)) (C : ℕ), ∀ a,
      (p.run a).1 = expandStep a ∧ (p.run a).2 ≤ C*(popSize a+1) := by
  let T := fun a : WorkArg F => (popSize a:ℝ)+1
  have b : Budget T := fun _ => by simp [T]
  have h := Fixed.var (F:=F) (X:=WorkArg F)
  have q : Fixed F (popSize (F:=F)) := h.fst.fst.fst.fst.fst.snd.fst.fst
  have r := Fixed.var (F:=F) (X:=WorkArg F × ℕ)
  have d := fixed_short (r.fst.fst.fst.fst.snd.snd.fst.get r.snd)
  have l := q.payTab blank_cost d (fun i => i) b (fun _ => by simp [T])
  obtain ⟨p,C,v⟩ := (Paid.input.pair l).thenFixed fixed_wireUp b
  refine ⟨p,C,fun a => ⟨(v a).1,?_⟩⟩
  exact_mod_cast (show ((p.run a).2:ℝ) ≤ C*((popSize a:ℝ)+1) from (v a).2)

end

end NR53.Front.Look
