import GeneralMatching.Restore.ContactCode

/-! 一つの節点を開く処理を開いた子の個数に対して計上する。 -/
namespace GM.Restore.P
open WM WM.Machine WM.Machine.Code Search Owner
noncomputable section

abbrev Place := Job × Indices × ℕ × Ports × List ℕ
abbrev Action := (ℕ × Files × Tags) × Box × Named

def pairs : Code ℝ (fun x : Place => GM.around (owner x.1.1 x.1.2.2 x.2.2.1) x.2.2.2.1) :=
  let a := (arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd.snd.fst)).seq Owner.P.owner
  (a.pair arg.snd.snd.snd.fst).seq GM.Ring.P.around

def attach : Code ℝ (fun x : Place => Restore.attach x.1.1 x.1.2.1 x.1.2.2 x.2.1
    x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let t := arg.fst.snd.snd
  let h := (arg.fst.fst.pair (t.pair (arg.snd.fst.pair arg.snd.snd.fst))).seq setPort
  let f := (arg.fst.pair (h.pair pairs)).seq touch
  t.pair (f.pair (pairs.append arg.snd.snd.snd.snd))

def expand : Code ℝ (fun x : Action => Restore.expand x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let n := arg.fst.fst
  let u := arg.snd.snd
  let x := arg.snd.fst
  let a := (n.pair (arg.fst.snd.snd.pair u.fst)).pair (x.fst.pair u.snd)
  let t := a.seq (Owner.P.switch false)
  let v := (n.pair (x.snd.fst.pair u.fst)).seq port
  let job := n.pair (arg.fst.snd.fst.pair t)
  (job.pair (x.snd.fst.pair (v.pair (u.snd.pair x.snd.snd)))).seq attach

def walk : Code ℝ (fun x : (ℕ × Files × Tags) × Box × Listing =>
    Restore.walk x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  scan arg.snd.snd arg.snd.fst ((arg.fst.fst.pair arg.snd).seq expand)

theorem pair_length (a : ℕ) (l : Ports) : (GM.around a l).length ≤ l.length := by
  have h (q : Ports) : (alternate q).1.length ≤ q.length ∧ (alternate q).2.length ≤ q.length := by
    induction q with
    | nil => exact ⟨le_rfl,le_rfl⟩
    | cons x q ih =>
      obtain ⟨i,e⟩ := x
      simp only [alternate_cons,List.length_cons]; omega
  exact (h (turn a l)).2.trans (turn_length ..)

theorem pairs_time (n : ℕ) (b : Files) (t : Atlas) (h : Indices) (v : ℕ) (l : Ports) (M : List ℕ) :
    pairs.time ((n,b,t),h,v,l,M) ≤ 175*square n+175*l.length+100 := by
  have := Owner.P.owner_time n t v
  have := GM.Ring.P.around_time (owner n t v) l
  unfold pairs square; scalar_time; omega

theorem attach_time (n : ℕ) (b : Files) (t : Atlas) (h : Indices) (v : ℕ) (l : Ports) (M : List ℕ) :
    attach.time ((n,b,t),h,v,l,M) ≤ 1700*square n*l.length+1200*square n := by
  have := pairs_time n b t h v l M
  have := setPort_time n t h v
  have := touch_time n b t (Restore.setPort n t h v) (GM.around (owner n t v) l)
  have := append_le pairs arg.snd.snd.snd.snd ((n,b,t),h,v,l,M)
  have le := pair_length (owner n t v) l
  have := Nat.mul_le_mul_left (square n) le
  have := square_le n
  have := Nat.mul_le_mul_right l.length (square_le n)
  unfold attach; scalar_time
  simp only [Nat.mul_assoc,Nat.add_mul,Nat.one_mul,snd,arg,time_seq,time_atom,Op.steps] at *
  omega

theorem expand_time (n : ℕ) (b : Files) (q : Tags) (x : Box) (u : Named) :
    expand.time ((n,b,q),x,u) ≤ 2300*square n*u.2.length+1700*square n := by
  have := Owner.P.switch_time false n q u.1 x.1 u.2
  have := port_time n x.2.1 u.1
  have := attach_time n b (Owner.switch false n q u.1 x.1 u.2) x.2.1
    (Restore.port n x.2.1 u.1) u.2 x.2.2
  have := square_le n
  have := Nat.mul_le_mul_right u.2.length (square_le n)
  unfold expand; scalar_time
  simp only [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at *
  omega

theorem walk_time (n : ℕ) (b : Files) (q : Tags) (x : Box) (l : Listing) :
    walk.time ((n,b,q),x,l) ≤ 2300*square n*cells l+1740*square n*l.length+25 := by
  unfold walk
  apply le_trans (scan_sum _ _ _ _ (fun a => a.2.length) (2300*square n) (1700*square n+20) ?_)
  · have := Nat.mul_le_mul_right l.length (square_le n)
    scalar_time
    simp only [cells,Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at *
    omega
  · intro a _ w; have := expand_time n b q w a; scalar_time; omega

end
end GM.Restore.P

