import NR53.BundleWalkerInput
import NR53.BusyChargeEdge
import NR53.BundleWalkerArithmetic
import NR53.BundleCloseFinish
import NR53.BundleRestEnd

/-! A jump updates the boundary, the saved tablet and the two cursors in the same physical record. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel

def JumpSpec (p : Code F (Walker F) (Walker F)) (C K : ℕ) : Prop :=
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} (u : c.Place) (α : ℕ),
      OrderTree.Log.Cut c.J c.tree w.ranksIn c.ρ u.N α →
      let y := p.run (u.walk α)
      ∃ (v : c.Place) (κ : ℕ), Jumped u v κ ∧ y.1 = v.walk κ ∧ ∃ t, y.2 ≤ t+K ∧
        t + C*(v.credit*c.stride) ≤ C*((u.credit+2)*c.stride + (c.J+2))

theorem jumping (F : Type) [Field F] [DecidableEq F] :
    ∃ p C K, 0 < C ∧ JumpSpec (F:=F) p C K := by
  obtain ⟨q,C,h,pr⟩ := jump_code F
  obtain ⟨p,K,r⟩ := through fixed_switch fixed_resumeJump q
  refine ⟨p,C,K,h,?_⟩
  intro n U H _ D R x P w c u α cut
  let z := q.run (u.selector α)
  obtain ⟨v,g,ptr,s,time⟩ := pr u α cut
  refine ⟨v,z.1.1.2,g,?_,z.2,(r _).2,time⟩
  rw [(r _).1]
  dsimp only [resumeJump,Place.walk]
  rw [ptr,s]
  rfl

/-! Read the marked key, dispatch the corresponding action, then pass that key in the old order. -/
def ActSpec (p : Code F (Walker F) (Walker F)) (C K : ℕ) : Prop :=
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} (u : c.Place) (i : Fin n), w.guide.active i → u.N = c.ρ i →
      let y := p.run (u.walk (OrderTree.Log.key c.tree i))
      ∃ v : c.Place, v.N = c.ρ i+1 ∧ y.1 = v.walk (OrderTree.Log.key c.tree i+1) ∧
      ∃ t e j m a, Crossed u v t e j m ∧ y.2 ≤ a+K ∧
        a + C*v.treeCost ≤ C*((t+2+8*(m+1)*(c.β+1))*c.rate+u.treeCost)

theorem acting (F : Type) [Field F] [DecidableEq F] :
    ∃ p C K, 0 < C ∧ ActSpec (F:=F) p C K := by
  obtain ⟨q,C,h,pr⟩ := action_code F
  obtain ⟨p,K,r⟩ := through fixed_action fixed_resume q
  refine ⟨p,C,2+K,h,?_⟩
  intro n U H _ D R x P w c u i a eq
  let src := u.walk (OrderTree.Log.key c.tree i)
  obtain ⟨l,g,v,n₀,ret,t,e,j,m,run,cost⟩ := pr u i a eq
  have d := r src
  dsimp only [src] at d
  rw [walk_action u a] at d
  refine ⟨v,n₀,?_,t,e,j,m,l,run,?_,cost⟩
  · rw [d.1,ret]
    rfl
  · apply d.2.trans
    rw [g]
    omega

/-! Logical description of exactly the explicit iterations, interleaved with implicit intervals. -/
inductive Trip : c.Place → c.Place → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | endAt {a u : c.Place} {α : ℕ} : Jumped a u α → u.N = n → Trip a u 0 0 0 0 0
  | go {a u v z : c.Place} {α : ℕ} {i : Fin n} {t e j m t' e' j' m' l : ℕ} :
    Jumped a u α → i ∈ a.borders → u.N = c.ρ i → v.N = c.ρ i+1 →
    Crossed u v t e j m → Trip v z t' e' j' m' l →
    Trip a z (t+t') (e+e') (j+j') (m+m') (l+1)

theorem Trip.finish (d : Trip u z t e j m l) : z.N = n := by
  induction d with
  | endAt _ eq => exact eq
  | go _ _ _ _ _ _ ih => exact ih

theorem Trip.played (d : Trip u z t e j m l) :
    w.Playback c.ρ c.Z c.award c.old c.pins u.u z.u j := by
  induction d with
  | endAt g => exact g.played
  | go g _ _ _ y _ ih =>
    exact .join (by simpa only [zero_add] using (Playback.join g.played y.played)) ih

theorem Trip.amort (d : Trip u z t e j m l) :
    w.Amortized c.β c.ρ u.N u.u u.s z.N z.u z.s t e j := by
  induction d with
  | endAt g => exact g.amort
  | go g _ _ _ y _ ih =>
    simpa only [zero_add] using Amortized.trans w g.amort (Amortized.trans w y.amort ih)

theorem Trip.evolves (d : Trip u z t e j m l) : Evolves u.s.1.2.1 z.s.1.2.1 := by
  induction d with
  | endAt g => rw [g.index];exact .refl _
  | go g _ _ _ y _ ih =>
    rw [← g.index]
    exact y.evolves.trans ih

theorem Trip.size (d : Trip u z t e j m l) :
    u.fee + m ≤ z.fee ∧ e ≤ 2*m+7*l := by
  induction d with
  | endAt g => exact ⟨g.fee,le_rfl⟩
  | go g _ _ _ y _ ih =>
    have := g.fee
    have := y.entries
    have := y.mass
    omega

/-! One uniform triple of programs with all constants fixed before the input dimensions are quantified. -/
section

structure Driver (F : Type) [Field F] [DecidableEq F] where
  jump : Code F (Walker F) (Walker F)
  act : Code F (Walker F) (Walker F)
  ask : Code F (Walker F) Bool
  a : ℕ
  j : ℕ
  q : ℕ
  A : ℕ
  J : ℕ
  act_pos : 0 < A
  jump_pos : 0 < J
  act_ok : ActSpec act A a
  jump_ok : JumpSpec jump J j
  test : ∀ z, (ask.run z).1 = unfinished z ∧ (ask.run z).2 ≤ q

theorem driver (F : Type) [Field F] [DecidableEq F] : Nonempty (Driver F) := by
  obtain ⟨j,J,y,q,g⟩ := jumping F
  obtain ⟨a,A,x,p,f⟩ := acting F
  obtain ⟨z,r,e⟩ := fixed_unfinished (F:=F)
  exact ⟨⟨j,a,r,x,y,z,A,J,p,q,f,g,e⟩⟩

theorem speed_pos (c : w.ScanEnv) : 0 < c.speed := by unfold speed;omega
theorem stride_le (c : w.ScanEnv) : c.stride ≤ c.rate := by
  unfold stride rate explicitRate;omega

namespace Driver
variable (d : Driver F)

def scale := d.a+d.j+d.q+d.A+d.J+8
def body := d.act.seq d.jump
def walkLoop := Guard.code d.ask d.body

theorem pos : 0 < d.scale := by unfold scale;omega

theorem check_tail (u : c.Place) :
    (d.ask.run (u.walk (OrderTree.Log.tail c.tree))).1 = false := by
  rw [(d.test _).1]
  exact decide_eq_false (Nat.lt_irrefl _)

theorem check_key (u : c.Place) (a : w.guide.active i) :
    (d.ask.run (u.walk (OrderTree.Log.key c.tree i))).1 = true := by
  rw [(d.test _).1]
  exact decide_eq_true (c.file.stop i (c.present a))

end Driver

end

/-! Execute one selected rank and the following jump and charge every lookup, branch, and guard. -/
namespace Driver
variable (d : Driver F)

theorem each (u : c.Place) (a : w.guide.active i) (h : u.N = c.ρ i) :
    let src := u.walk (OrderTree.Log.key c.tree i)
    let y := d.body.run src
    ∃ (v z : c.Place) (κ t e j m : ℕ), v.N = c.ρ i+1 ∧ Crossed u v t e j m ∧
      Jumped v z κ ∧ y.1 = z.walk κ ∧
      (d.ask.run src).2 + y.2 + 7 + d.scale*z.reserve ≤
        d.scale * (allowance c.β t m 1*c.speed + u.reserve) := by
  let src := u.walk (OrderTree.Log.key c.tree i)
  obtain ⟨v,q,g,t,e,j,m,y,r,l,p⟩ := d.act_ok u i a h
  have cut := c.file.cut_past (c.present a)
  rw [← q] at cut
  obtain ⟨z,κ,k,s,b,x₀,b₀⟩ := d.jump_ok v _ cut
  dsimp only [body,Code.run]
  rw [g]
  refine ⟨v,z,κ,t,e,j,m,q,r,k,s,?_⟩
  unfold Place.reserve
  rw [k.tree]
  apply one_charge d.act_pos d.jump_pos (by unfold scale;omega) (by unfold scale;omega)
    c.rate_pos c.stride_le r.entries r.cursor p b₀
  have f := (d.test src).2
  unfold src at f
  unfold scale
  omega

/-! Run the bounded loop. The rank strictly increases on each true guard, and no unused fuel is charged. -/
theorem tail_run (u : c.Place) (f : ℕ) :
    let src := u.walk (OrderTree.Log.tail c.tree)
    let y := d.walkLoop.run (src,f)
    y.1 = src ∧ y.2 ≤ d.scale := by
  unfold walkLoop
  dsimp only
  cases f with
  | zero => rw [Guard.zero];exact ⟨rfl,d.pos⟩
  | succ f =>
    rw [Guard.stop _ _ _ _ (d.check_tail u)]
    have a := (d.test (u.walk (OrderTree.Log.tail c.tree))).2
    exact ⟨rfl,by unfold scale;dsimp only;omega⟩

theorem allow_add (β a t m e l : ℕ) :
    allowance β a m 1 + (allowance β t e l+1) = allowance β (a+t) (m+e) (l+1)+1 := by
  unfold allowance
  ring

theorem loop_step {a b p q r h k C : ℕ}
    (x : a + C*q ≤ C*(h+p)) (y : b + C*r ≤ C*(k+q)) :
    a+b+C*r ≤ C*(h+k+p) := by
  rw [Nat.mul_add] at x y
  rw [Nat.mul_add,Nat.mul_add]
  omega

set_option maxHeartbeats 1000000 in
theorem follow (f : ℕ) {a : c.Place} (g : Jumped a u α) (h : n ≤ u.N + f) :
    let y := d.walkLoop.run (u.walk α,f)
    ∃ (z : c.Place) (t e j m l : ℕ),
      Trip a z t e j m l ∧ y.1 = z.walk (OrderTree.Log.tail c.tree) ∧
      y.2 + d.scale*z.reserve ≤
        d.scale * ((allowance c.β t m l+1)*c.speed + u.reserve) := by
  induction f using Nat.strong_induction_on generalizing a u α with
  | h f ih =>
    rcases g.gate.2.2.2.2 with ⟨q,rfl⟩|⟨i,e,p,rfl⟩
    · obtain ⟨eq,r⟩ := d.tail_run u f
      refine ⟨u,0,0,0,0,0,.endAt g q,eq,?_⟩
      rw [Nat.mul_add d.scale]
      exact Nat.add_le_add_right (r.trans (Nat.le_mul_of_pos_right _
        (Nat.mul_pos (Nat.succ_pos _) c.speed_pos))) _
    have b := (w.border_iff.mp e).1
    have cut := c.cutoff i b
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨v,z,κ,t,l,j,m,q,x,y,r,cost⟩ := d.each u b p
      have inc := y.gate.1
      obtain ⟨s,t',e',j',m',l',trip,eq,k⟩ := ih f (Nat.lt_succ_self _) y (by omega)
      dsimp only [walkLoop]
      rw [Guard.go _ _ _ _ (d.check_key u b)]
      dsimp only
      rw [r]
      refine ⟨s,t+t',l+e',j+j',m+m',l'+1,.go g e p q x trip,eq,?_⟩
      have z' := loop_step cost k
      rw [← Nat.add_mul,allow_add] at z'
      exact z'

/-! Charge the initial jump separately, then use the rank count from the input as a safe depth bound. -/
def fuel : Code F (Walker F) ℕ :=
  .seq .fst (.seq .fst (.seq .snd (.seq .fst (.seq .snd (.seq .fst (.seq .snd (.seq .snd .fst)))))))

theorem fuel_read (u : c.Place) (α : ℕ) : (fuel (F:=F)).run (u.walk α) = (n,0) := by
  simp only [fuel,Code.run,Nat.zero_add]
  rfl

def throughRanks := (d.jump.pair fuel).seq d.walkLoop

theorem entering (h : Jumped u v α)
    (p : t + d.J*(v.credit*c.stride) ≤ d.J*((u.credit+2)*c.stride + (c.J+2)))
    (a : k ≤ t+d.j) :
    k + d.scale*v.reserve ≤ d.scale*(4*c.speed+u.reserve) := by
  have g := Bundle.rescale d.jump_pos p (show d.J ≤ d.scale by unfold scale;omega)
  have y : ((u.credit+2)*c.stride+(c.J+2))+1+u.treeCost ≤ 4*c.speed+u.reserve := by
    unfold speed Place.reserve
    rw [Nat.add_mul u.credit]
    have := c.stride_le
    omega
  have z : d.j ≤ d.scale := by unfold scale;omega
  apply le_trans _ (Nat.mul_le_mul_left d.scale y)
  unfold Place.reserve
  rw [h.tree,Nat.mul_add d.scale u.treeCost,Nat.mul_add d.scale _ u.treeCost,
    Nat.mul_add d.scale _ 1,Nat.mul_one]
  omega

theorem main (u : c.Place) (h : u.N = 0) :
    let y := d.throughRanks.run (u.walk 0)
    ∃ (z : c.Place) (t e j m l : ℕ),
      Trip u z t e j m l ∧ y.1 = z.walk (OrderTree.Log.tail c.tree) ∧
      y.2 + d.scale*z.reserve ≤
        d.scale * ((allowance c.β t m l+5)*c.speed + u.reserve) := by
  obtain ⟨v,α,jump,ret,k,x₀,bill⟩ := d.jump_ok u 0 (by rw [h];exact OrderTree.Log.cut_zero ..)
  obtain ⟨z,t,e,j,m,l,r,y,s⟩ := d.follow n jump (Nat.le_add_left ..)
  have time := loop_step (d.entering jump bill x₀) s
  rw [← Nat.add_mul,show 4+(allowance c.β t m l+1) = allowance c.β t m l+5 by omega] at time
  simp only [throughRanks,Code.run,fuel_read,ret,Nat.add_zero]
  exact ⟨z,t,e,j,m,l,r,y,time⟩

end Driver

/-! Projection into the terminal pass, without a gratuitous vector parameter or precomputed list. -/
def lastInput (z : Walker F) : Bundle.FinalInput F :=
  let m := z.1.1.2
  let v := z.1.2.2
  let h : Splice.Settings F := ((m.1.1,m.1.2.1),m.2.1,badgeAll m.1.1.2,m.2.2)
  (v.1,(z.1.1.1,h),z.1.2.1,(v.2.1,z.2.1.1),(v.1.1,Reserve.nil),m.1.2,0,fun _ => false)

theorem fixed_lastInput : Fixed F (lastInput (F:=F)) := by
  have z := Fixed.var (X:=Walker F) (F:=F)
  have m := z.fst.fst.snd
  have v := z.fst.snd.snd
  have g := m.fst.fst.snd
  have r : Fixed F (fun t : Walker F => badgeAll (track t)) :=
    ((Fixed.bit true).pair (Fixed.num 0).empty).pair (g.pair (.num 0))
  have h := (m.fst.fst.pair m.fst.snd.fst).pair (m.snd.fst.pair (r.pair m.snd.snd))
  exact v.fst.pair ((z.fst.fst.fst.pair h).pair (z.fst.snd.fst.pair
    ((v.snd.fst.pair z.snd.fst.fst).pair
      ((v.fst.fst.pair Reserve.fixed_nil).pair (m.fst.snd.pair
        ((Fixed.num 0).pair (Fixed.bit false).empty))))))

def lastMass (c : w.ScanEnv) (v : Delayed.Desk F w.peel.Tops (Fin n)) :=
  2*c.events.1 + 2*orderedCost (setup x n c.β) v.L

structure Ended (u : c.Place) (s : Pause F) (v : Delayed.Desk F w.peel.Tops (Fin n))
    (T : Finset ℕ) (t e j : ℕ) : Prop where
  whole : ∃ k, w.Entire c.ρ c.Z n u.u v u.b k
  played : w.Playback c.ρ c.Z c.award c.old c.pins u.u v j
  house : w.Houses c.ρ n n u.names v T c.β s.1.1
  fixed : sameCatalog u.s s
  allocated_le : s.1.1.1.1.2.1.2 ≤ c.tree.1.2+3*n
  index : Evolves u.s.1.2.1 s.1.2.1
  lists : More (Reserve.seed x.1.1.1.1.1.2 c.events) s.1.2.1 (2*orderedCost (setup x n c.β) v.L)
  bill : w.Amortized c.β c.ρ u.N u.u u.s n v s t e j
  size : e ≤ 4*c.events.1+4*c.lastMass v+1
  ready : w.ReadyBook s.1.2.1 v.L
  notes : Notes u.s.1.1 s.1.1 t

/-! On any checkpoint at the sentinel, execute the entire terminal branch and bound its actual time. -/
def exitFee (c : w.ScanEnv) (v : Delayed.Desk F w.peel.Tops (Fin n)) (t : ℕ) :=
  t+2+lastAllotment c.events.1 (c.lastMass v) c.β

def ExitSpec (p : Code F (Walker F) (Pause F)) (C K : ℕ) : Prop :=
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} (u : c.Place), u.N = n →
      let y := p.run (u.walk (OrderTree.Log.tail c.tree))
      ∃ v T t e j a, Ended u y.1 v T t e j ∧ y.2 ≤ a+K ∧
       a + C*prepay c.height T ≤ C*(c.exitFee v t*c.rate+u.treeCost)

set_option maxHeartbeats 1600000 in
theorem exiting (F : Type) [Field F] [DecidableEq F] :
    ∃ p C K, 0 < C ∧ ExitSpec (F:=F) p C K := by
  obtain ⟨p,C,pos,run⟩ := finish_program F
  obtain ⟨K,y,r⟩ := fixed_lastInput (F:=F)
  refine ⟨y.seq p,C,K,pos,?_⟩
  intro n U H _ D R x P w c u h
  have q := u.rest
  rw [h] at q
  obtain ⟨v,T,k,t,j,e,whole,pr,loc,fixed,slots,bound,reach,lists,ok,bill,len,ns,time⟩ := run w c.docket
    (s:=u.s) (base:=c.base) c.supply_ok c.ranked c.schedule c.timed c.notices c.file c.valid c.grid c.high
    c.roster u.organized u.support q u.space
  let src := u.walk (OrderTree.Log.tail c.tree)
  dsimp only [Code.run]
  rw [(r _).1]
  rw [u.height] at time
  refine ⟨v,T,t,e,j,(p.run (lastInput src)).2,
    ⟨⟨k,whole⟩,.visit (t:=k) le_rfl q.stop ?_,loc,fixed,slots.trans ((Nat.add_le_add_right u.allocated_le k).trans
      ((Nat.add_assoc ..).le.trans (Nat.add_le_add_left bound _))),reach,lists,?_,len,ok,ns⟩,?_,time⟩
  · rw [nextSet,ite_eq_right (lt_irrefl _)]
    exact pr
  · rw [h];exact bill
  · exact (Nat.add_le_add_right (r _).2 _).trans_eq (Nat.add_comm ..)

/-! Each physical iteration has a distinct old rank, charged against the obstacles of this very execution. -/
section
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
  {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {Q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}

theorem edge_in (g : Jumped a u α) (i₀ : i ∈ a.borders)
    (h : u.N = c.ρ i) (h' : v.N = c.ρ i+1) (z₀ : Crossed u v t e j m)
    (p : Trip v z t₄ e₄ j₄ m₄ l) (s : w.Entire c.ρ c.Z n z.u d₀ z.b k)
    (b : Evolves z.s.1.2.1 Q) : i ∈ w.obstacles y c.ρ c.Z d₀ Q := by
  have pass := g.span
  rw [h] at pass
  have fr : w.Frozen c.events u.s.1.2.1 u.u := w.frozen_at u.rest.state.toBuffer
  rw [g.index] at fr
  obtain ⟨_,v₀⟩ := z₀.advances
  have done := v.rest.stop.done
  rw [h'] at v₀ done
  have ev := z₀.evolves.trans (p.evolves.trans b)
  rw [g.index] at ev
  obtain ⟨_,chain⟩ := (p.played.checked w).run
  exact w.edge_charged y c.ranked c.schedule c.inj s c.notices fr ev.more.choose_spec
    a.rest.stop pass (Place.at h).stop v₀ done (chain.trans s.rest) i₀

theorem Trip.distinct (p : Trip u z t e j m l) (s : w.Entire c.ρ c.Z n z.u d₀ z.b k)
    (b : Evolves z.s.1.2.1 Q) :
    l ≤ #((w.obstacles y c.ρ c.Z d₀ Q).filter fun i => u.N ≤ c.ρ i) := by
  induction p with
  | endAt => exact Nat.zero_le _
  | @go a u v z α i t e j m t' e' j' m' l g i₀ h h' z₀ p ih =>
    let W := w.obstacles y c.ρ c.Z d₀ Q
    let B := W.filter fun i => v.N ≤ c.ρ i
    have r : l ≤ #B := ih s b
    have h₀ : a.N ≤ c.ρ i := g.gate.1.trans_eq h
    have k₀ : i ∈ W := edge_in y g i₀ h h' z₀ p s b
    have a₀ : i ∉ B := fun f => (Nat.not_succ_le_self _) (h'.symm.le.trans (mem_filter.mp f).2)
    have z₁ : insert i B ⊆ W.filter (fun j => a.N ≤ c.ρ j) := by
      apply insert_subset (mem_filter.mpr ⟨k₀,h₀⟩)
      intro j d
      obtain ⟨m,l⟩ := mem_filter.mp d
      exact mem_filter.mpr ⟨m,h₀.trans ((Nat.le_succ _).trans (h'.symm.le.trans l))⟩
    exact (Nat.succ_le_succ r).trans ((card_insert_of_notMem a₀).symm.le.trans (card_le_card z₁))

end

/-! Relate the ranked loop and the terminal branch for the same physical run. -/
section
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}

structure Scanned (u : c.Place) (s : Pause F)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (T : Finset ℕ) (t e j m l : ℕ) : Prop where
  history : ∃ z t₁ t₂ e₁ e₂ j₁ j₂, Trip u z t₁ e₁ j₁ m l ∧ Ended z s v T t₂ e₂ j₂ ∧
    t = t₁+t₂ ∧ e = e₁+e₂ ∧ j = j₁+j₂

theorem Scanned.played (d : Scanned u s d₀ T t e j m l) :
    w.Playback c.ρ c.Z c.award c.old c.pins u.u d₀ j := by
  obtain ⟨_,_,_,_,_,_,_,p,q,_,_,rfl⟩ := d.history
  exact .join p.played q.played

theorem Scanned.amort (d : Scanned u s d₀ T t e j m l) :
    w.Amortized c.β c.ρ u.N u.u u.s n d₀ s t e j := by
  obtain ⟨_,_,_,_,_,_,_,p,q,rfl,rfl,rfl⟩ := d.history
  exact Amortized.trans w p.amort q.bill

theorem Scanned.complete (d : Scanned u s d₀ T t e j m l) :
    (∃ v b k, w.Entire c.ρ c.Z n v d₀ b k) ∧
    (∃ names, w.Houses c.ρ n n names d₀ T c.β s.1.1) ∧ pauseHeight s = c.height ∧
    More (Reserve.seed x.1.1.1.1.1.2 c.events) s.1.2.1 (2*orderedCost (setup x n c.β) d₀.L) := by
  obtain ⟨z,_,_,_,_,_,_,_,q,_⟩ := d.history
  exact ⟨⟨_,_,q.whole⟩,⟨_,q.house⟩,q.fixed.1.trans z.height,q.lists⟩

def billSize (c : w.ScanEnv) (v : Delayed.Desk F w.peel.Tops (Fin n)) (t m l : ℕ) :=
  allowance c.β t m l + 8 + lastAllotment c.events.1 (c.lastMass v) c.β

end

end NR53.Front.Look.ScanEnv
