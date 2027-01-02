import NR15.Flag.Motion
import NR53.EventsExtreme

/-! One numerical trial at any prescribed positive cap. Its reported
width is clipped once, so even a cap event uses no subsequent trial.
For an exceptional move we use the full horizon. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Decision
open NR53 NR53.Branched NR53.Branched.Events NR53.Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {r p n : ℕ} {A : Mat F r p}
  {t : TreeData} {G : Locations r t.1 (count t+1)}
  {S : Selection r} {J : Selection p} {w : Mem Bool} {a : Mem ℤ}
  {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}

def chosen (z : Branched.Job F) (M : ℕ) := extreme (planTo z.1 M) (measure z M)
def delta (z : Branched.Job F) (M : ℕ) := min M (extent z)
def lift (z : Branched.Job F) (d : ℕ) : Motion.Plan :=
  (d,uplift z.1.1.1 (planAt z d),(planAt z d).2.2.2.2.2)

structure Exact (z : Branched.Job F) (M : ℕ) : Prop where
  width : chosen z M = delta z M
  amounts : clip (count z.1.2.2.1+1) (delta z M) (measure z M) = measure z (delta z M)

variable (b : ForSet r t S G) (v : ∀ i : Fin r, w i.val = true ↔ i ∈ S)
include b v
local notation "X" => request r p a t w
local notation "D" => readTree r t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Z" => ((X,key) : Branched.Job F)
variable (u : Ready A (fun i => a i.val) J S (readTree r t) key)
  (h : Feasible A (fun i => a i.val) (readTree r t) J S)
  (lim : G.Maxima A (fun i => a i.val) (readTree r t) J S f)
include u h lim
local notation "Y" => planTo X M
local notation "L" => measure Z M

theorem choose_eq : chosen Z M = delta Z M := by
  obtain ⟨_,k,⟨e,r₀⟩,d⟩ := bounded b v u h lim
  have c : Y.1.2 = true ↔ (G.nodes S).special S.card := b.special v
  have l (i : Fin (count t+1)) : Y.2.2.1 i.val = true ↔ i ∈ G.pick S := b.pick_eq v i
  let j := largest Y.2.2.1 (grade Y L) (count t+1)
  have q : j < count t + 1 :=
    (largest_bound _ _ _).elim id (fun a => a.trans_lt (Nat.succ_pos _))
  let i : Fin (count t+1) := ⟨j,q⟩
  have a := largest_spec Y.2.2.1 (grade Y L) (count t+1) k.val k.isLt ((l _).mpr e)
  have w : i ∈ G.pick S := (l _).mp a.1
  have g : grade Y L k.val ≤ grade Y L i.val := a.2
  have m (s : Fin (count t+1)) (p : s ∈ G.pick S) : L s.val = min M (f s) := by
    have w := congrFun (measured (M:=M) b v u h lim) s
    simpa only [Locations.width,ite_eq_left p] using w
  change L i.val = min M (extent Z)
  rw [m i w,d]
  unfold grade at g
  rw [m k e,m i w] at g
  by_cases s : (G.nodes S).special S.card
  · rw [ite_eq_left s] at r₀
    rw [ite_eq_left (c.mpr s),ite_eq_left (c.mpr s)] at g
    exact le_antisymm (min_le_min_left M (r₀ i w)) (by omega)
  · rw [ite_eq_right s] at r₀
    rw [ite_eq_right (mt c.mp s),ite_eq_right (mt c.mp s)] at g
    exact le_antisymm (by omega) (min_le_min_left M (r₀ i w))

theorem exactness : Exact Z M := by
  refine ⟨choose_eq b v u h lim,?_⟩
  change clip (count t+1) (delta Z M) L = measure Z (delta Z M)
  rw [← clipped b v u h lim M,← clipped b v u h lim (delta Z M)]
  funext i
  by_cases e : i < count t+1
  · simp only [clip,tab_in _ _ e,← min_assoc]
    rw [min_eq_left (show delta Z M ≤ M from min_le_left ..)]
  simp only [clip,tab_out _ _ (le_of_not_gt e)]

theorem next (d : ℕ) :
    readTree r (t.1,(lift Z d).2.2) =
      G.move D (G.width S (fun i => min d (f i))) := by
  rw [← measured b v u h lim]
  exact b.motion _

theorem charge (d : ℕ) (i : Fin r) :
    (D).price i - ((lift Z d).2.1 i.val:ℤ) = (readTree r (t.1,(lift Z d).2.2)).price i - d := by
  let k := G.site i
  have q : measure Z d k.val ≤ d := by
    have s := congrFun (measured (M:=d) b v u h lim) k
    rw [s,Locations.width]
    split <;> [exact min_le_left _ _; exact Nat.zero_le _]
  have y : (planAt Z d).2.1.2.1 i.val = k.val := (b.seat i).symm
  change (readTree r t).price i - (uplift r (planAt Z d) i.val:ℤ) = _
  rw [show readTree r (t.1,(lift Z d).2.2) = G.move D (fun j => measure Z d j.val) from
    b.motion _,uplift,tab_in _ _ i.isLt,y]
  change (readTree r t).price i - ((d-measure Z d k.val:ℕ):ℤ) =
    (readTree r t).price i + measure Z d k.val - d
  omega

end NR15.Flag.Decision
