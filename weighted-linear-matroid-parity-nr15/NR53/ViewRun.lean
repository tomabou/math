import NR53.ViewEvents
import NR53.ViewExecute

/-! Relate the counted loop to execution from any start index. The unique initial guard is charged in run_all and each event advances the loop and pays for the following guard. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}

section
variable {c : Device F}

def pieces (c : Device F) (a : Film F) (i : ℕ) (s : Pocket F) : ℕ → Pocket F × ℕ
  | 0 => (s,0)
  | k+1 =>
    let u := c.action.run ((a,i),s)
    let y := pieces c a (i+1) u.1 k
    (y.1,u.2+2+y.2)

theorem pieces_agree (k : ℕ) :
    let u := iterations c.action.run a s i
    let v := pieces c a i u.1 k
    iterations c.action.run a s (i+k) = (v.1,u.2+v.2) := by
  induction k generalizing i with
  | zero => simp [pieces]
  | succ k ih =>
    rw [show i + (k+1) = i+1+k by omega,ih]
    simp only [pieces,iterations,Nat.add_assoc]

theorem run_all (c : Device F) (a : Film F) (k : ℕ) :
    let u := c.input.run a
    let v := pieces c a 0 u.1 k
    c.runAll.run (a,k) = (v.1,u.2+(1+v.2)) := by
  have p := pieces_agree (c:=c) (a:=a) (s:=(c.input.run a).1) (i:=0) k
  rw [zero_add] at p
  simp only [Device.runAll,Code.run,p,iterations,zero_add]

def hook (c : Device F) (r n k t : ℕ) :=
  k*(c.u+2) + c.B*(r+1)*(t+k*(n+1))

theorem hook_join (c : Device F) (r n k t i : ℕ) :
    c.u+c.B*(r+1)*(t+(n+1))+2+hook c r n k i = hook c r n (k+1) (t+i) := by
  unfold hook;ring

theorem hook_mono {t j : ℕ} (c : Device F) (r n k : ℕ) (e : t ≤ j) :
    hook c r n k t ≤ hook c r n k j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right e _)) _

end

/-! Composition over any finite suffix. The visit certificate used for the amortized bound is obtained from the run on the same shortened inputs and copied pockets. -/
section
variable {c : Device F} {s' : Pocket F} {z' : Carried F}

theorem plays_tail (u : Plays a i x (d::ds)) :
    Plays a (i+1) (hopBack x) ds := by
  cases u with | step _ _ _ b => exact b

theorem run_pieces (c : Device F) (f : Formed n a) (p : Plays a i x ds)
    (h : w.Available ρ a.2.1.2 s) (q : Dated x ds) (e : w.AlignedSteps a.2.1.2 ds.length) :
    ∃ k, w.Visits c.g.ranked c.g.B ρ ds k ∧
      Denotes (destination x ds.length) n (pieces c a i s ds.length).1 ∧
      (pieces c a i s ds.length).2 ≤
        hook c a.1.2 n ds.length (k+sideFee c.g n x ds.length) := by
  induction ds generalizing U H D R x P ρ s i with
  | nil =>
    refine ⟨0,?_,fun v => (h v).map,Nat.zero_le _⟩
    rw [Visits]
  | cons d l ih =>
    cases q with
    | cons _ ties rest =>
      rw [List.length_cons,AlignedSteps] at e
      obtain ⟨b,_,_⟩ := p.showing
      obtain ⟨v,z',k,t,u⟩ := w.short_run c.g (h b) e.1 ties
      obtain ⟨j,r,jb⟩ := given_input (c:=c) f w.state.root.data.length p b u.run
      unfold Returns at r
      simp only [List.length_cons,destination,pieces,r]
      have y₀ := plays_tail p
      cases l with
      | nil =>
        refine ⟨k,?_,denotes w.next.root.data.length u.map,?_⟩
        · rw [Visits]
          exact ⟨v,k,0,u.visit,rfl,Or.inl ⟨rfl,rfl⟩⟩
        have m := hook_mono c a.1.2 n 1 (u.last.trans (Nat.add_le_add_left
          (side_last c.g n x) _))
        refine le_trans ?_ m
        simpa only [pieces,List.length_nil,hook,one_mul,add_zero,add_assoc,add_left_comm,add_comm]
          using Nat.add_le_add_right jb 2
      | cons d' l =>
        obtain ⟨y⟩ := w.next.inspect rest.pos
        obtain ⟨s₀,t₀⟩ := u.later y
        obtain ⟨k',v₀,m',j'⟩ := ih (i:=i+1) y y₀ (y.resumed s₀) rest (e.2 y)
        refine ⟨k+k',?_,m',?_⟩
        · rw [Visits]
          exact ⟨v,k,k',u.visit,rfl,Or.inr ⟨y,v₀⟩⟩
        rw [side_step _ _ _ w.positive y.positive]
        refine (Nat.add_le_add (Nat.add_le_add_right jb 2) j').trans ?_
        rw [hook_join]
        exact hook_mono _ _ _ _ ((Nat.add_le_add_right t₀ _).trans_eq (by ring))

/-! Full execution and all prefixes use the same program. The input restriction names just the physical data, not the states produced by the scan. -/
theorem playback (c : Device F) (f : Formed n a) (p : Plays a 0 x ds)
    (q : Dated x ds) (e : w.AlignedSteps a.2.1.2 ds.length) :
    let y := c.runAll.run (a,ds.length)
    ∃ k, w.Visits c.g.ranked c.g.B (initialOrder x) ds k ∧
      Denotes ((tick^[ds.length]) x) n y.1 ∧
      y.2 ≤ c.u+c.A*(a.1.2+1)*(c.C*((n+1)*(x.1.1.1.1.1.2+1))+(n+1)) +
        (1+hook c a.1.2 n ds.length (k+sideFee c.g n x ds.length)) := by
  obtain ⟨s,t,y,m,z⟩ := w.beginning c f p.showing
  obtain ⟨k,h,b,j⟩ := w.run_pieces c f p (m _) q e
  rw [q.endpoint] at b
  unfold Returns at y
  simp only [run_all,y]
  exact ⟨k,h,b,Nat.add_le_add z (Nat.add_le_add_left j _)⟩

theorem show_prefix (c : Device F) (f : Formed n a) (p : Plays a 0 x ds)
    (q : Dated x ds) (e : w.AlignedSteps a.2.1.2 ds.length)
    (k : ℕ) (h : k ≤ ds.length) :
    Denotes ((tick^[k]) x) n (c.runAll.run (a,k)).1 := by
  obtain ⟨_,_,b,_⟩ := w.playback c f (p.shorten k) (q.shorter k)
    (w.aligned_mono e ((List.length_take_le k ds).trans h))
  rw [List.length_take,min_eq_left h] at b
  exact b

/-! Account for the fixed input adapters, copying, each guard, and the read multiplier. No dimension-dependent quantity enters the implementation constant. -/
def Device.rate (c : Device F) :=
  c.u+1+c.A*(c.C+1)+(c.u+2)+c.B*(c.g.B+(c.g.A+3*c.g.C)+1)

def spentOn (c : Device F) (r n m k t : ℕ) :=
  c.u + c.A*(r+1)*(c.C*((n+1)*(m+1))+(n+1)) + (1+hook c r n k t)

theorem spentOn_le (c : Device F) (r n m k t l : ℕ)
    (y : (n+1)*(m+1) ≤ l) (h : k*(n+1) ≤ l)
    (b : t ≤ (c.g.B+(c.g.A+3*c.g.C))*l) :
    spentOn c r n m k t ≤ (r+1)*(c.rate*l) := by
  have p := (Nat.le_mul_of_pos_right _ (Nat.succ_pos m)).trans y
  have q := (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)).trans h
  have u : 1 ≤ (r+1)*l := by
    exact le_trans (by omega : 1 ≤ l) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have e : c.u+1 ≤ (c.u+1)*((r+1)*l) := Nat.le_mul_of_pos_right _ u
  have f : k*(c.u+2) ≤ ((r+1)*l)*(c.u+2) :=
    Nat.mul_le_mul_right _ (q.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have a := Nat.mul_le_mul_left (c.A*(r+1)) (Nat.add_le_add (Nat.mul_le_mul_left c.C y) p)
  have g := Nat.mul_le_mul_left (c.B*(r+1)) (Nat.add_le_add b h)
  refine le_trans ?_ ((Nat.add_le_add (Nat.add_le_add e a) (Nat.add_le_add f g)).trans_eq ?_)
  · unfold spentOn hook;omega
  · unfold Device.rate;ring

end

end NR53.Front.Look
