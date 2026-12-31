import Rank2.OnlinePivot.Update
import Rank2.OnlineLocal.Offset
import Rank2.PivotLocal.Phase

/-! A call of the local solver is followed by a Boolean test. Its unit
source toll pays for advancing the counter, testing the continuation
flag, and preparing the next call only when needed. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Rank2.OnlinePivot
open Large Online PivotLocal
variable {A : Wire} {a b c : ℕ} {q : Flow A A Bool}

@[macro_inline] def continueOn (e : EF q a b) (ht : Toll q 1)
    (hc : a+b+2 ≤ c) {s : Code A A} (next : Unit → EC s c 1) :
    EC (q.route (fun j => if j then s else .arg)) c 1 := by
  let k (j : Bool) : EC (if j then s else Code.arg) c 2 :=
    EC.branchI next (fun _ => EC.arg)
  exact {
    run := fun h x => chain (e.run h x) (fun v => (k v.1).run h v.2)
    ok := by
      intro K _ _ N h x y hx
      obtain ⟨u,w,hr,hu,hp⟩ := e.ok h hx
      have hk := (k (e.run h x).val.1).ok h hu
      rw [hr.route]
      refine ⟨hk.rep.mono (by simp only [attach,Nat.add_assoc];exact le_rfl),
        congrArg (max _) hk.peak,?_⟩
      exact hp.offset hk.paid (ht.trace hr) (by omega) (by omega)
    same := fun h g x => (e.same h g x).chain (fun v => (k v.1).same h g v.2) }

@[macro_inline] def repeatWhile {p : ℕ → Code A A}
    (e : EF q a b) (ht : Toll q 1) (hc : a+b+2 ≤ c)
    (hz : p 0 = .arg) (hs : ∀ i, p (i+1) = q.route (fun j => if j then p i else .arg)) :
    ∀ i, EC (p i) c 1 :=
  descend (P:=fun i => EC (p i) c 1)
    (fun _ => by rw [hz];exact EC.arg)
    (fun i _next => by rw [hs i];exact continueOn e ht hc _next)

structure Steps (A : Wire) where
  q : Flow A A Bool
  p : ℕ → Code A A

@[noinline,nospecialize] def iterate (s : Guard (Steps A))
    (e : EF s.spec.q a b) (ht : Toll s.spec.q 1) (hc : a+b+2 ≤ c)
    (hz : s.spec.p 0 = .arg)
    (hs : ∀ i, s.spec.p (i+1) = s.spec.q.route (fun j => if j then s.spec.p i else .arg)) :
    ∀ i, EC (s.spec.p i) c 1 :=
  repeatWhile (p:=s.spec.p) e ht hc hz hs

@[macro_inline] def iterateAt {p : ℕ → Code A A}
    (e : EF q a b) (ht : Toll q 1) (hc : a+b+2 ≤ c)
    (hz : p 0 = .arg) (hs : ∀ i, p (i+1) = q.route (fun j => if j then p i else .arg)) :
    ∀ i, EC (p i) c 1 :=
  Guard.call (P:=fun t : Steps A => EF t.q a b → Toll t.q 1 → t.p 0 = .arg →
    (∀ i, t.p (i+1) = t.q.route (fun j => if j then t.p i else .arg)) →
    ∀ i, EC (t.p i) c 1)
    (fun g r h z l => iterate g r h hc z l) ⟨q,p⟩ e ht hz hs

variable {d n p m s v w H G H' k t : ℕ} {P : Polynomial ℕ}
  {o : Team d n p m s v w H G H' k t P}

theorem cycle_price (o : Team d n p m s v w H G H' k t P) : Toll o.cycle 1 := by
  unfold Team.cycle
  refine Toll.bind (m:=0) (n:=1) (f:=fun _ : Unit => o.respond) (Toll.keep (Toll.exec _ (AtLeast.none _))) ?_
  intro _
  unfold Team.respond
  exact Toll.test (Toll.exec _ (AtLeast.none _)) (Toll.exec _ (AtLeast.none _)) (AtLeast.none _)

/-- The two ordinal dictionaries are required only after an actual
improvement. A fully applied runner keeps their allocation inside
the selected branch, whose two panel sweeps pay for them. -/
structure Upgrade (s : ℕ) where
  v : ℕ
  w : ℕ
  H : ℕ
  G : ℕ
  J : ℕ
  rig : Rig s v w H G J

@[noinline,nospecialize] def upgrade (d m : ℕ) (u : Guard (Upgrade s))
    (f : RigEC u.spec.rig) (hi : Fintype.card (Fin n) ≤ s*s) (hj : Fintype.card (Fin p) ≤ s*s) :
    EC (Board.increment u.spec.rig d m hi hj) 1024 2304 :=
  f.increment d m hi hj

@[noinline,nospecialize] def useUpgrade (d m : ℕ) (u : Guard (Upgrade s))
    (f : RigEC u.spec.rig) (hi : Fintype.card (Fin n) ≤ s*s) (hj : Fintype.card (Fin p) ≤ s*s)
    {K : Type} [Field K] [DecidableEq K] (g : K → ℕ) (x : Storage (PivotLocal.Pair d n p m) K) :=
  (upgrade d m u f hi hj).run g x

@[noinline,nospecialize] def afterSuccess (d m : ℕ) (u : Guard (Upgrade s))
    (f : RigEC u.spec.rig) (hi : Fintype.card (Fin n) ≤ s*s) (hj : Fintype.card (Fin p) ≤ s*s) :
    EC (Board.increment u.spec.rig d m hi hj) 1024 2304 where
  run g x := useUpgrade d m u f hi hj g x
  ok := fun g _ _ hx => (upgrade d m u f hi hj).ok g hx
  same := fun g h x => (upgrade d m u f hi hj).same g h x

@[macro_inline] def cycleEC (f : RigEC o.rig) (e : EC o.search c 0)
    (hc : 4096 ≤ c) : EF o.cycle c 16 := by
  let a : EC (Board.query d n p m) c 5 := by emit_ec
  let t : EC (Board.increment o.rig d m o.rows o.cols) c 2304 :=
    (Guard.call (P:=fun u : Upgrade s =>
      RigEC u.rig → EC (Board.increment u.rig d m o.rows o.cols) 1024 2304)
      (fun u h => afterSuccess d m u h o.rows o.cols) ⟨v,w,H,G,H',o.rig⟩ f).mono (d:=c) (by omega) le_rfl
  let p : EF o.respond c 0 := EF'.test (EC.snd.seq EC.fst)
    (fun _ => EF.exec t true) (fun _ => EF.exec EC.fst false) (by omega)
  exact ((EF.exec (a.seq e) ()).keep.bind (f:=fun _ => o.respond) (fun _ => p)).mono
    le_rfl (by decide)

@[macro_inline] def playEC (f : RigEC o.rig) (e : EC o.search c 0)
    (hc : 4096 ≤ c) (i : ℕ) : EC (o.play i) (c+18) 1 :=
  iterateAt (p:=o.play) (cycleEC (o:=o) f e hc) (cycle_price o)
    (by omega) (by rw [Team.play]) (by intro j; rw [Team.play]) i

end Rank2.OnlinePivot
