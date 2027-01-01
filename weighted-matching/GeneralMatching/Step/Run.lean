import GeneralMatching.Step.Decide

/-! 1 回の試行。ビット列を与えると成否、更新結果、費用が一意に決まる。 -/
namespace GM
open WM Finset Move Peel Marks
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {T N S A R E : Nodes} {n i j e D Q : ℕ}
  {u : Stage} {m : Market} {y : ℕ → ℝ} {t : ℕ → ℕ} {l : Listing} {w : GM.Edges}
  {c r z : ℕ → Money}


abbrev Submit := P.Batch × ℕ × Stage × Access × GM.Edges × GM.Edges × Coins.Row
abbrev RoundIn := P.Batch × ℕ × Stage × GM.Edges × Coins.Row

def roundBody (p : Near.Plan) (n Q k D V : ℕ) (u : Stage) (s : Access)
    (w v : GM.Edges) (r : Coins.Row) :=
  let a := line p n Q V D u s v r
  certify p n Q k D V (updateData n D u s w v a)

def attempt (p : Near.Plan) (n Q k D V : ℕ) (u : Stage) (w : GM.Edges) (r : Coins.Row) :=
  let s := access n u
  roundBody p n Q k D V u s w (cutEdges n s.2.1 w) r

def stepCost (p : Near.Plan) (n : ℕ) :=
  Twin.cost p n + checkCost p n + 60000 * square n * 2^n + 7000

theorem stepCost_bound (p : Near.Plan) : Growth.Bound p.D p.degree (stepCost p) := by
  have f := (Growth.Bound.log p.D).plus 1
  have h := ((f.pow 2).times 60000).mul (Chain.pow_bound p.Dpos)
  exact ((((Twin.cost_bound p).add (checkCost_bound p)).add h).plus 7000).cast
    (by unfold Near.Plan.degree; omega)

namespace P
open WM.Machine WM.Machine.Code
def execute (p : Near.Plan) : Code ℝ (fun x : Submit =>
    GM.line p x.1.1 x.1.2.1 x.2.1 x.1.2.2.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) :=
  let b := arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.snd.fst.pair arg.fst.snd.snd.snd))
  (b.pair (arg.snd.snd.fst.pair (arg.snd.snd.snd.fst.pair arg.snd.snd.snd.snd.snd))).seq (line p)

def result : Code ℝ (fun x : Submit × Answered =>
    GM.updateData x.1.1.1 x.1.1.2.2.2 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1 x.2) :=
  let b := arg.fst.fst
  let r := arg.fst.snd.snd
  let w := r.snd.snd
  ((b.fst.pair b.snd.snd.snd).pair (r.fst.pair (r.snd.fst.pair
    (w.fst.pair (w.snd.fst.pair arg.snd))))).seq updateData

def roundBody (p : Near.Plan) : Code ℝ (fun x : Submit =>
    GM.roundBody p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2.1
      x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) :=
  let a := (arg.pair (execute p)).seq result
  (arg.fst.pair (arg.snd.fst.pair a)).seq (certify p)

def attempt (p : Near.Plan) : Code ℝ (fun x : RoundIn =>
    GM.attempt p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let n := arg.fst.fst
  let s := (n.pair arg.snd.snd.fst).seq access
  let w := arg.snd.snd.snd.fst
  let v := ((n.pair s.snd.fst).pair w).seq cutEdges
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair
    (s.pair (w.pair (v.pair arg.snd.snd.snd.snd)))))).seq (roundBody p)

end P

variable {p : Near.Plan} {J : Graph} {s : Access} {v : GM.Edges} {k : ℕ}

namespace Launch
variable (a : Launch J p n Q D u s w v F G K T N m y t)
  (eq : D = Phase.width G.V.card k)
  (ok : Phase.Valid G.V.card k m.deficit (∑ i ∈ m.V, t i))
  (active : G.V.card < k*k)
include a eq ok active

theorem verify (x : Coins.Draw J) :
    let r := Coins.row x
    let y' := line p n Q J.n D u s v r
    let out := roundBody p n Q k D J.n u s w v r
    (out = none → ¬Independent (upper (a.trial.snap x).keep.prune G.toEnds)
      (observed F G T (F.branch \ N) y x y'.2).2) ∧
    Accepted G n k m.deficit (∑ i ∈ m.V, t i) out ∧
    (P.certify p).time ((n,Q,k,D),J.n,updateData n D u s w v y') ≤ checkCost p n := by
  obtain ⟨f,h,read⟩ := a.trial.play a.current.parts a.current.marks a.current.equal x
  let ans := line p n Q J.n D u s v (Coins.row x)
  have crop' := Play.update_ok (a:=ans) h a.current a.limits.size a.limits.input a.rows
    a.tables (a.paints x) read rfl
  have cert := crop'.certify a.limits.size a.good a.cap (k:=k)
    (fun _ _ part keep => h.step part keep eq ok active)
  rw [a.limits.v] at cert
  exact cert

open scoped BigOperators in
theorem rare :
    (𝔼 x : Coins.Draw J, (Schedule.missed J
      (roundBody p n Q k D J.n u s w v (Coins.row x)) : ℝ)) ≤ 1 :=
  a.trial.rare _ (fun x => (a.verify eq ok active x).1)


theorem time (x : Coins.Draw J) :
    (P.roundBody p).time ((n,Q,k,D),J.n,u,s,w,v,Coins.row x) ≤
      Twin.cost p n + checkCost p n + 41000*square n*Q+5600 := by
  have cert := (a.verify eq ok active x).2.2
  have f := a.current
  have lp := P.line_time a x
  have t := P.updateData_time (n:=n) (u:=u) (a:=line p n Q J.n D u s v (Coins.row x)) s
    rfl (f.order.count f.base.toDesign) (f.counts a.limits.size).1 a.limits.length a.length a.cap
  have le := Nat.mul_le_mul_right Q (square_le n)
  unfold P.roundBody P.result P.execute
  scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at le lp t ⊢
  omega

theorem checked (x : Coins.Draw J) :
    Accepted G n k m.deficit (∑ i ∈ m.V, t i) (roundBody p n Q k D J.n u s w v (Coins.row x)) :=
  (a.verify eq ok active x).2.1

end Launch

variable {d a₀ : ℕ}

open scoped BigOperators in
theorem attempt_spec (g : Limits J G w n Q) (good : Near.Good p n)
    (h : Tracks n G u k d a₀) (ok : Phase.Valid J.n k d a₀) (active : J.n < k*k) :
    let D := Phase.width J.n k
    (∀ x : Coins.Draw J, Accepted G n k d a₀ (attempt p n Q k D J.n u w (Coins.row x)) ∧
      (P.attempt p).time ((n,Q,k,D),J.n,u,w,Coins.row x) ≤ stepCost p n) ∧
    (𝔼 x : Coins.Draw J, (Schedule.missed J
      (attempt p n Q k D J.n u w (Coins.row x)) : ℝ)) ≤ 1 := by
  obtain ⟨F,K,T,N,m,y,t,h,rfl,rfl⟩ := h
  have valid : Phase.Valid G.V.card k m.deficit (∑ i ∈ m.V, t i) := g.v.symm ▸ ok
  have active' : G.V.card < k*k := g.v.symm ▸ active
  have hk : 0 < k := Nat.pos_of_ne_zero fun e => by simp [e] at active
  have a := h.launch g good (Phase.width_pos hk valid.small) (g.size.width hk valid.small)
  dsimp only
  refine ⟨?_,?_⟩
  · intro x
    have ht := a.time rfl valid active' x
    have post := a.checked rfl valid active' x
    rw [g.v] at ht post
    refine ⟨post,?_⟩
    have ht₁ := P.access_time n u
    have ht₂ := P.cutEdges_time n (access n u).2.1 w
    obtain ⟨hlen,hcell⟩ := h.counts g.size
    have lw := g.length
    have := Nat.mul_le_mul_left n hlen
    have := Nat.mul_le_mul_left n hcell
    have := Nat.mul_le_mul_left n lw
    have := Nat.mul_le_mul_right Q (square_le n)
    have := Nat.mul_le_mul_left (square n) g.size.capacity
    unfold P.attempt stepCost
    scalar_time
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at *
    omega
  · have z := a.rare rfl valid active'
    rw [g.v] at z
    exact z

end
end GM

