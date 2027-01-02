import NR53.EventsPort
import NR53.Argmax
import NR53.EchoCache
import NR53.BranchedCommit

/-! The extreme width is read from the single global trial by a scan over the chosen sites. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Events
section
open Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}

def horizon (z : Job F) := limitOf (plain z)
def grade (y : Plan) (l : Mem ℕ) (i : ℕ) : ℤ :=
  if y.1.2 then (l i:ℤ) else 0 - (l i:ℤ)
def extreme (y : Plan) (l : Mem ℕ) := l (largest y.2.2.1 (grade y l) y.2.1.1)
def fullWidth (z : Job F) := extreme (planTo z.1 (horizon z)) (measure z (horizon z))
def clip (n d : ℕ) (l : Mem ℕ) := tab 0 n (fun i => min d (l i))

structure Eligible (z : Job F)  : Prop extends Bounded z where
  same : fullWidth z = extent z
  clipped : clip (count z.1.2.2.1+1) (extent z) (measure z (horizon z)) =
    measure z (extent z)
  trialReady : ∀ M, Front.EchoCheck.admissible (trial z M)
  moveReady : Front.EchoCheck.admissible (start (prepare z) (extent z))

variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)

local notation "Z" => ((X,key) : Job F)
variable (u : Ready A (fun i => a i.val) J S (readTree m t) key)
  (h : Feasible A (fun i => a i.val) (readTree m t) J S)
  (lim : G.Maxima A (fun i => a i.val) (readTree m t) J S f)
include u h lim
local notation "Y" => planTo X (horizon Z)
local notation "L" => measure Z (horizon Z)

theorem whole (i : Fin (count t+1)) (a : i ∈ G.pick S) : L i.val = f i := by
  have z := congrFun (measured (M:=horizon Z) b v u h lim) i
  simp only [Locations.width,ite_eq_left a] at z
  exact z.trans (min_eq_right (lim i a).cap)

theorem selected : fullWidth Z = extent Z := by
  obtain ⟨_,k,⟨e,r⟩,d⟩ := bounded b v u h lim
  have c : Y.1.2 = true ↔ (G.nodes S).special S.card := b.special v
  have l (i : Fin (count t+1)) : Y.2.2.1 i.val = true ↔ i ∈ G.pick S := b.pick_eq v i
  let j := largest Y.2.2.1 (grade Y L) (count t+1)
  have q : j < count t + 1 :=
    (largest_bound _ _ _).elim id (fun a => a.trans_lt (Nat.succ_pos _))
  let i : Fin (count t+1) := ⟨j,q⟩
  have a := largest_spec Y.2.2.1 (grade Y L) (count t+1) k.val k.isLt ((l _).mpr e)
  have w : i ∈ G.pick S := (l _).mp a.1
  have g : grade Y L k.val ≤ grade Y L i.val := a.2
  have tk := whole b v u h lim k e
  have ti := whole b v u h lim i w
  change L i.val = _
  rw [ti,d]
  unfold grade at g
  rw [tk,ti] at g
  by_cases s : (G.nodes S).special S.card
  · rw [ite_eq_left s] at r
    rw [ite_eq_left (c.mpr s),ite_eq_left (c.mpr s)] at g
    exact le_antisymm (r i w) (by omega)
  · rw [ite_eq_right s] at r
    rw [ite_eq_right (mt c.mp s),ite_eq_right (mt c.mp s)] at g
    exact le_antisymm (by omega) (r i w)

theorem clipped (M : ℕ) : clip (count t+1) M L = measure Z M := by
  funext i
  by_cases e : i < count t + 1
  · let j : Fin (count t+1) := ⟨i,e⟩
    rw [clip,tab_in _ _ e]
    change min M (L j.val) = measure Z M j.val
    have r := congrFun (measured (M:=M) b v u h lim) j
    have g := congrFun (measured (M:=horizon Z) b v u h lim) j
    simp only [Locations.width] at r g
    by_cases k : j ∈ G.pick S
    · rw [whole b v u h lim j k,r,ite_eq_left k]
    · rw [g,r,ite_eq_right k,ite_eq_right k,Nat.min_zero]
  · simp only [clip,measure,Locations.Limits.values,fitTable,tab,
      show (planTo X M).2.1.1 = count t+1 from rfl,ite_eq_right e]

theorem eligible : Eligible Z := by
  refine ⟨(bounded b v u h lim).1,selected b v u h lim,clipped b v u h lim _,?_,?_⟩
  · intro M
    have q := u.adjust (L':=Ordinary.shift (readTree m (planTo X M).2.2.2.2) M)
      v (fun i => b.price_to (p:=p) (a:=a) v i.val)
    obtain ⟨n,U,H,i,j,D₀,R,P,f,m',g,c⟩ := q
    exact Front.EchoCheck.accepted (c.checked M)
  · obtain ⟨n,U,H,i,j,D₀,R,P,f,m',g,c⟩ := prepared b v u h lim
    exact Front.EchoCheck.accepted (c.stacked (extent Z))

end

/-! The maximum or minimum and the clipped vector use a scalar scan and a tabulation. -/
section
open Front Forest Phase Locations Graph
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {M : I → ℕ}
  {live : I → Mem Bool} {T : I → ℝ}

theorem paid_extreme {y : I → Plan} {l : I → Mem ℕ}
    (h : Budget T) (w : ∀ i, ((y i).2.1.1:ℝ) ≤ T i) :
    Paid F (fun i => (y i,l i)) (fun i => extreme (y i) (l i)) T := by
  let X := Plan × Mem ℕ
  have v := Fixed.var (F:=F) (X:=X)
  have u := Fixed.var (F:=F) (X:=X × ℕ)
  have q := (u.fst.snd.get u.snd).asInt
  have s := u.fst.fst.fst.snd.branch q ((Fixed.int 0).minus q)
  have p := v.fst.snd.fst.fst.argmax (u.fst.fst.snd.snd.fst.get u.snd) s
    (fun i => (y i,l i)) h w
  exact (Paid.input.snd.pair p).thenFixed (Fixed.left.get Fixed.right) h

theorem paid_clip {l : I → Mem ℕ} {n d : I → ℕ}
    (h : Budget T) (w : ∀ i, (n i:ℝ) ≤ T i) :
    Paid F (fun i => (n i,d i,l i)) (fun i => clip (n i) (d i) (l i)) T := by
  let X := ℕ × ℕ × Mem ℕ
  have v := Fixed.var (F:=F) (X:=X)
  have u := Fixed.var (F:=F) (X:=X × ℕ)
  have a := u.fst.snd.fst
  have b := u.fst.snd.snd.get u.snd
  have s := ((a.lt b).branch a b).congr
    (g:=fun x : X × ℕ => min x.1.2.1 (x.1.2.2 x.2))
    (fun x => by simp only [decide_eq_true_eq];split <;> omega)
  exact v.fst.payTab (.num 0) s _ h w

theorem paid_horizon (z : I → Job F) :
    Paid F z (fun i => horizon (z i)) (fun i => work (z i)) :=
  (Paid.input.fst.pair Paid.input.snd.fst).seq (paid_limitOf (fun i => plain (z i)))

end

end NR53.Branched.Events
