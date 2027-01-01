import FastLDMI.HI.Code.Trail

/-! # Linear-time code for a complete parent climb -/
namespace FastLDMI.HI.Code
open LDMI Finset Sum

variable {T I R A B C : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "D" => Board T I R K
local notation "P" => Trail T I R K
local notation "N" => size T I R
local notation "E" => D × W × W

def hopCell : Cell z K (fun p : P => hop p) 5000 := by
  let p := Cell.input z K P
  let B := p.fst
  let u := p.snd.fst
  let v := p.snd.snd.fst
  let l := p.snd.snd.snd.fst
  let r := p.snd.snd.snd.snd
  let a := B.owner u
  let b := B.owner v
  let x := (B.pair u).seq (priority z K)
  let y := (B.pair v).seq (priority z K)
  let endAt := p.use (.inR (A := P))
  let zero : Cell z K (fun _ : P => (0:ℕ)) 1 := .op .zNat
  let root := (x.binary zero .same).and (y.binary zero .same)
  let l' := a.binary l .cons
  let r' := b.binary r .cons
  let up := (B.pair ((B.parent a).pair (v.pair (l'.pair r)))).use (.inL (B := P))
  let down := (B.pair (u.pair ((B.parent b).pair (l.pair r')))).use (.inL (B := P))
  let move := (y.binary x .atMost).branch up down
  let proc := (a.eqV b).branch endAt (root.branch endAt move)
  exact proc.cap (m := 5000) (by simp only [Atom.ticks]; omega)

def Plan.iterate {z : Schedule T I R} {K : Type} [Field K] [DecidableEq K]
    {fuel : A → ℕ} {b : A → B} {f : B → B ⊕ C} {i j k : ℕ}
    (n : Cell z K fuel i) (a : Cell z K b j) (step : Cell z K f k) :
    Plan z K (fun x => repeatStep f (fuel x) (b x))
      (fun x => i+j+2 + (2 + fuel x*(k+4))) :=
  ⟨_,.repeat n.plan.run a.plan.run step.plan.run,fun x =>
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (n.le x) (a.le x)) _)
      (repeat_le step.le _ _)⟩

def followPlan :
    Plan z K (fun p : E => follow (2*z.axis.len+1) (p.1,p.2.1,p.2.2,[],[]))
      (fun _ => 20000*N) := by
  let p := Cell.input z K (E)
  let l : Cell z K (fun _ : E => ([] : List W)) 1 := .op .empty
  let b := p.fst.pair (p.snd.fst.pair (p.snd.snd.pair (l.pair l)))
  let n : Cell z K (fun _ : E => z.axis.len) 1 := .op (.len .vertex)
  let fuel := (n.use .double).binary (.op .oneNat) .plus
  let run := Plan.iterate fuel b (hopCell z K)
  let y := Cell.right z K (E) P
  apply (run.cases y.plan y.plan).fit
  · intro x
    unfold follow
    simp only [id_eq]
    split <;> rename_i q e
    · change repeatStep hop (2*z.axis.len+1) (x.1,x.2.1,x.2.2,[],[]) = inl q at e
      rw [e]
    · change repeatStep hop (2*z.axis.len+1) (x.1,x.2.1,x.2.2,[],[]) = inr q at e
      rw [e]
  intro x
  simp only [Atom.ticks,axis_len,size]
  split <;> omega

def packPlan :
    Plan z K (fun p : P => pack p) (fun p => 100*N + 10*tally p) := by
  let a := (Cell.input z K P).snd
  let L := Plan.mark .vertex a.snd.snd.fst.plan
  let R := Plan.mark .vertex a.snd.snd.snd.plan
  apply (a.fst.plan.pair (a.snd.fst.plan.pair (L.pair R))).cap
  intro x
  simp only [id_eq,tally,Lane.axis,axis_len,Atom.ticks,size]
  omega

def climb : Plan z K (fun p : E =>
    let q := p.1.climb (2*z.axis.len+1) p.2.1 p.2.2
    (q.c,q.g,q.left,q.right)) (fun _ => 21000*N) := by
  apply ((followPlan z K).seq (packPlan z K)).fit
  · intro x
    rw [(follow_correct ..).1]
    simp [packFork]
  intro x
  have len := (follow_correct (2*z.axis.len+1) x.1 x.2.1 x.2.2 [] []).2
  have bound : z.axis.len < N := by rw [axis_len]; exact size.support
  simp only [List.length_nil,add_zero] at len
  omega

end FastLDMI.HI.Code
