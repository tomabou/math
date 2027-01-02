import NR15.Tier.NjDay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Anchor


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Ride
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type} {δ : ℝ}
  {t : Stage F} {n d q k j i p r f u : ℕ}
  {V W : t.Snapshot} {X Y Z K J H : Selection t.pairs} {S S₀ : Selection t.rows}
  {b z : Port.Book F} {h : Pitch} {clocks : Mem ℕ} {y : Bunch F} {m : Chart.Marks F}
  {ν : ℤ}
local notation "A" => t.array.matrix
local notation "R" => radius t
local notation "cost₀" => markedCost t.charge V.marks
open NR15.Root.Solo.Relaunch NR15.Payments NR15.Stairs.Gangway
open NR15.Flag.StaticCost NR15.Flag.Lookahead
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

open NR15.Tenure NR15.Tune NR15.Terrain
variable {a : Design} {w ℓ : ℕ} {solver : Tools F δ}
  [NeZero n] {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
local notation "X₀" => (Snapshot.chosen (Port.view t b))
local notation "Z₀" => (Snapshot.marks (Port.view t b))
local notation "V₀" => shadow t b K
local notation "h₀" => pitch a t w d
local notation "j₀" => latest (a.P (radius t)) clocks a.d
local notation "T₀" => a.target (radius t) w (latest (a.P (radius t)) clocks a.d)
local notation "B₀" => bid a t w
open NR15.Run
variable {U : Type} {xs : ι → U} {T : ι → ℝ} {Q : ι → ℕ} {ts : ι → Stage F}
  {ws ns ds : ι → ℕ} {cs : ι → Mem ℕ} {ys : ι → Bunch F} {bs : ι → Port.Book F}


open NR15.Root.Solo NR15.Marks
variable {S : ℝ} {stop₀ : Pop.StopPoint F} {out : Direct.Storage F} {y₀ j₁ : Mem Bool}
local notation "Y₀" => oldMark t.pairs y₀
local notation "J₀" => oldMark t.pairs j₁
local notation "pair₀" => choice y y₀ b
local notation "k₀" => distance (Snapshot.chosen (Port.view t b)) (oldMark t.pairs y₀)
local notation "P₀" => a.P (radius t)

variable {os : ι → Pop.StopPoint F}


theorem open_within {Y' : Type} {zs : ι → Y'}
    (v : a.Ready δ)
    (p : Paced F xs zs T (fun i => logFactor (36*a.N (radius (ts i)) (span (ts i))))) :
    Paced F xs zs T (fun i => (ts i).limit 1) := by
  obtain ⟨P,C,D,h⟩ := p
  refine ⟨P,C,D*multiplier a,fun i q K e r => h i q K e ?_⟩
  rw [mul_assoc] at r
  exact (Nat.mul_le_mul_left _ (delay v _)).trans r

set_option maxHeartbeats 2200000 in
theorem paced_resume [∀ i, NeZero (ns i)]
    (ok : a.Ready δ)
    (b : Budget T) (l : ∀ i, (radius (ts i):ℝ) ≤ T i)
    (h : ∀ i, Charges solver a (ts i) (ws i) (ns i) (ds i) (cs i) (bs i)
      ((os i).1-1) (os i).2.1 (os i).2.2.1 (os i).2.2.2 (T i))
    (o : Paced F (fun i => Engine.packet (ts i) (ws i,ns i,ds i,cs i,ys i,bs i))
      os T (fun i => (ts i).limit 1)) :
    Paced F (fun i => Engine.packet (ts i) (ws i,ns i,ds i,cs i,ys i,bs i))
      (fun i => resumeAt solver a (ts i) (ws i) (ns i) (ds i) (cs i) (bs i) (os i))
      T (fun i => (ts i).limit 1) := by
  let X := fun i => Engine.packet (ts i) (ws i,ns i,ds i,cs i,ys i,bs i)
  let Q := fun i => (ts i).limit 1
  have base := Paced.input (F:=F) (a:=X) (T:=T) (Q:=Q)
  have r := base.snd
  have w := base.fst.snd.fst
  have n := base.fst.snd.snd.fst
  have d := base.fst.snd.snd.snd.fst
  have c := base.fst.snd.snd.snd.snd.fst
  have z := base.fst.snd.snd.snd.snd.snd.snd
  have p := base.fst.fst.fst.fst
  have s : Paced F X (fun i => span (ts i)) T Q :=
    p.thenFixed ((Fixed.num 20).times (Fixed.right.inc .left)) b
  have key := compute_pitch a b l r w s d
  have tm := compute_target a b l r w c
  have lvl := o.fst.thenFixed (show Fixed F (fun i : ℕ => i-1) by circuit) b
  have x := o.snd.fst.pair (o.snd.snd.fst.pair z.snd.snd)
  have pre := key.pair (n.pair (p.snd.pair (lvl.pair
    (tm.pair (z.fst.fst.pair (o.snd.snd.snd.pair x))))))
  have data := pre.pair (c.pair z)
  have paid := paced_open (solver:=solver) (pts:=fun i => pitch a (ts i) (ws i) (ds i))
    (ts:=ts) (ns:=ns) (cs:=cs) (ys:=fun i => (os i).2.1)
    (ys₀:=fun i => (os i).2.2.1) (js:=fun i => (os i).2.2.2)
    (is₀:=fun i => (os i).1-1) (bs:=bs)
    (fun i => (h i).run) (fun i => (h i).level) (fun i => (h i).far)
  exact lvl.pair (data.seq (open_within (ts:=ts) ok (paid.mono (fun i => (h i).price))))

theorem paced_reopen [∀ i, NeZero (ns i)]
    (ok : a.Ready δ) (l : ∀ i, (radius (ts i):ℝ) ≤ T i)
    (paid : ∀ i, Reopened solver a (ts i) (ws i) (ns i) (ds i) (cs i) (ys i) (bs i) (T i)) :
    Paced F (fun i => Engine.packet (ts i) (ws i,ns i,ds i,cs i,ys i,bs i))
      (fun i => reopen solver a (ts i) (ws i) (ns i) (ds i) (cs i) (ys i) (bs i))
      T (fun i => (ts i).limit 1) :=
  paced_resume ok (fun i => (paid i).1.bound.1) l (fun i => (paid i).2)
    (paced_attempt (solver:=solver) ok l (fun i => (paid i).1))

end NR15.Anchor
