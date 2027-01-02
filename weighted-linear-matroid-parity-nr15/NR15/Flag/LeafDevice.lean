import NR15.Flag.LeafShort

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}

section
open Scope
variable {y : Drive F} {x : Cabinet F} {z : Carried F} {v : Held.Frame F} {r : ℕ}
open Skew Skew.Hubs Wedge

def LayerRunsBlock (g : LayerUnitScan F) (q : Code F (SceneArg (BatchArg F)) (Pocket F)) (C : ℕ) :=
  ∀ {a r n z t}, popSize (a,grids r a) = n →
    Returns g.step (expandStep_layer (a,grids r a)) z t →
      ∃ k, Returns q ((a,r),n) (saveFour n z) k ∧ k ≤ C*(r+1)*(t+(n+1))

theorem block_program_layer (g : LayerUnitScan F) :
    ∃ (q : Code F (SceneArg (BatchArg F)) (Pocket F)) (C : ℕ), LayerRunsBlock g q C := by
  obtain ⟨p,A,h⟩ := expand_program_layer F
  obtain ⟨q,B,s⟩ := wrap (p.seq g.step) grids_wire Fixed.var
  refine ⟨q,B*(A+1),?_⟩
  intro a r n z t e f
  let u := (a,grids r a)
  have y : Returns (p.seq g.step) u z ((p.run u).2 + t) := by
    unfold Returns at *
    simp only [Code.run,(h u).1,f,u]
  obtain ⟨k,m,c⟩ := s (n:=n) y
  refine ⟨k,m,c.trans ?_⟩
  have b : (p.run u).2 ≤ A*(n+1) := by rw [← e];exact (h u).2
  have l : (p.run u).2 + t + (n+1) ≤ (A+1)*(t+(n+1)) := by
    rw [add_mul,one_mul,mul_add];omega
  exact (Nat.mul_le_mul_left _ l).trans_eq (by ring)

structure LayerEngine (F : Type) [Field F] [DecidableEq F] where
  first : Code F (SceneArg (InitArg F)) (Pocket F)
  step : Code F (SceneArg (BatchArg F)) (Pocket F)
  A : ℕ
  B : ℕ
  C : ℕ
  g : LayerUnitScan F
  seed : Code F (Data F × ℕ) (Carried F)
  uniform : ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Skew.Family F (Fin n) U}
    {R : Skew.Hubs D H} {x : Cabinet F} {P : H → Wedge.FamilyOut F (Fin n)}
    (w : Look R x P),
    ∃! y : Carried F × ℕ,
      Returns seed (litData x.1.1,logFactor n) y.1 y.2 ∧
      (∀ base, w.Initialized (initialOrder x) base y.1) ∧
      y.2 ≤ C*((n+1)*(x.1.1.1.1.1.2+1))
  start : Wraps seed openGrid initialUse first A
  next : LayerRunsBlock g step B

theorem engine_layer (F : Type) [Field F] [DecidableEq F] : Nonempty (LayerEngine F) := by
  obtain ⟨p,C,f⟩ := initial_machine F
  obtain ⟨g⟩ := unit_scan_layer F
  obtain ⟨a,A,h⟩ := wrap p open_wire fixed_initialUse
  obtain ⟨b,B,l⟩ := block_program_layer g
  exact ⟨a,b,A,B,C,g,p,f,h,l⟩

end

/-! A stream of physical frames, stop times and tie records. Only valid axes of the top array are observed. The invariant does not assume any of the ranked results. -/
section
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : LayerEngine F}

section


variable {a : Film F}

def LayerTopsAt (a : Film F) (i : ℕ) (x : Cabinet F) :=
  (a.2.2.1 i).2 = fullHeads a.1.1 x

inductive LayerPlays (a : Film F) : ℕ → Cabinet F → List Alarm.Record → Prop
  | done {i : ℕ} {x : Cabinet F} (old : Exhibit a i x) : LayerPlays a i x []
  | step {i : ℕ} {x : Cabinet F} {d : Alarm.Record} {l : List Alarm.Record} (old : Exhibit a i x) (top : LayerTopsAt a i x)
      (time : a.2.2.2 i = (elapsed x,d)) (more : LayerPlays a (i+1) (hopBack x) l) :
      LayerPlays a i x (d :: l)

theorem LayerPlays.showing (p : LayerPlays a i x ds) : Exhibit a i x := by
  cases p with
  | done h | step h => exact h

theorem LayerPlays.shorten (p : LayerPlays a i x ds) (k : ℕ) : LayerPlays a i x (ds.take k) := by
  induction p generalizing k with
  | done h => simp;exact .done h
  | step h t l _ ih =>
    cases k with
    | zero => simp;exact .done h
    | succ k => rw [List.take_succ_cons];exact .step h t l (ih k)

end

/-! Fetch all arguments from the actual arrays. This includes charging access to the next frame and to the clock output. -/
section
variable {a : Film F}

structure LayerDevice (F : Type) [Field F] [DecidableEq F] extends LayerEngine F where
  input : Code F (Film F) (Pocket F)
  action : Code F (FrameArg F) (Pocket F)
  u : ℕ
  feed : ∀ {a z t}, Returns first (firstArgs a) z t →
    ∃ k, Returns input a z k ∧ k ≤ u+t
  fetch : ∀ {b z t}, Returns step (stepArgs b) z t →
    ∃ k, Returns action b z k ∧ k ≤ u+t


theorem device_layer (F : Type) [Field F] [DecidableEq F] : Nonempty (LayerDevice F) := by
  obtain ⟨g⟩ := engine_layer F
  obtain ⟨p,A,e⟩ := precompose g.first first_fixed
  obtain ⟨q,B,f⟩ := precompose g.step step_fixed
  refine ⟨g,p,q,A+B,?_,?_⟩
  · intro a z t y
    obtain ⟨k,b,c⟩ := e y
    exact ⟨k,b,by omega⟩
  · intro a z t y
    obtain ⟨k,b,c⟩ := f y
    exact ⟨k,b,by omega⟩

def LayerDevice.runAll (c : LayerDevice F) : Code F (Film F × ℕ) (Pocket F) :=
  .seq (.pair .id (.seq .fst c.input)) (.loop c.action)



end
end
end NR53.Front.Look
end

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
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : LayerEngine F}
variable {a : Film F}


theorem LayerTopsAt.pile (t : LayerTopsAt a i x) (f : Formed n a) :
    shortPile_layer (a.2.2.1 i).2 n = shortPile_layer (fullHeads n x) n := by
  rw [show (a.2.2.1 i).2 = _ from t,f.dim]

theorem popped_eq_layer (f : Formed n a) (h : x.1.1.1.1.1.1 = n)
    (p : LayerPlays a i x (d::ds)) (s : Pocket F) :
    popSize (popped a i s) = n ∧
    ∀ v : Held.Frame F, expandStep_layer (popped a i s) =
      shortInput_layer x n a.2.1.2 d (reloaded x n v s) := by
  cases p with
  | step o t l next =>
    obtain ⟨v,e,q⟩ := o
    obtain ⟨u,y,g⟩ := next.showing
    have b : popSize (popped a i s) = n := by
      simp only [popSize,popped,stepArgs,q,dock,Scope.plate,h]
    refine ⟨b,?_⟩
    intro b'
    rw [expandStep_layer,b]
    simp only [wireUp,popped,stepArgs,grid_zero,grid_one,q,g,l,
      t.pile f,dock,e.exact,y.exact,f.width]
    rfl

end NR53.Front.Look

end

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
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : LayerEngine F}
variable {a : Film F}
variable {c : LayerDevice F} {s' : Pocket F} {z' : Carried F}


theorem beginning_layer (c : LayerDevice F) (f : Formed n a) (p : Exhibit a 0 x) :
    ∃ b k, Returns c.input a b k ∧
      (∀ l, w.Available (initialOrder x) l b) ∧
      k ≤ c.u + c.A*(a.1.2+1)*(c.C*((n+1)*(x.1.1.1.1.1.2+1))+(n+1)) := by
  obtain ⟨⟨z,t⟩,⟨h,q,b⟩,_⟩ := c.uniform w
  change Returns c.seed _ z t at h
  rw [← exhibit_initial f p] at h
  obtain ⟨l,rl,bl⟩ := c.start (n:=n) h
  have r : Returns c.first (firstArgs a) (saveFour n z) l := by
    change Returns c.first (((firstArgs a).1.1,a.1.2),a.1.1) _ _
    rw [f.dim];exact rl
  obtain ⟨k,rk,bk⟩ := c.feed r
  exact ⟨_,k,rk,fun l => w.resumed (q l),bk.trans (Nat.add_le_add_left
    (bl.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right b _))) _)⟩

theorem given_input_layer (f : Formed n a) (h : x.1.1.1.1.1.1 = n)
    (p : LayerPlays a i x (d::ds)) (v : Held.Frame F)
    (r : Returns c.g.step (shortInput_layer x n a.2.1.2 d (reloaded x n v s)) z t) :
    ∃ k, Returns c.action ((a,i),s) (saveFour n z) k ∧
      k ≤ c.u + c.B*(a.1.2+1)*(t+(n+1)) := by
  obtain ⟨b,e⟩ := popped_eq_layer f h p s
  rw [← e v] at r
  let y := stepArgs ((a,i),s)
  obtain ⟨l,rl,bl⟩ := c.next (a:=y.1.1) (r:=a.1.2) b r
  have t₀ : Returns c.step (stepArgs ((a,i),s)) (saveFour n z) l := by
    change Returns c.step ((y.1.1,a.1.2),a.1.1) _ _
    rw [f.dim];exact rl
  obtain ⟨k,rk,bk⟩ := c.fetch t₀
  exact ⟨k,rk,bk.trans (Nat.add_le_add_left bl _)⟩

end NR53.Front.Look

end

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
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : LayerEngine F}
variable {a : Film F}

section
variable {c : LayerDevice F}

def pieces_layer (c : LayerDevice F) (a : Film F) (i : ℕ) (s : Pocket F) : ℕ → Pocket F × ℕ
  | 0 => (s,0)
  | k+1 =>
    let u := c.action.run ((a,i),s)
    let y := pieces_layer c a (i+1) u.1 k
    (y.1,u.2+2+y.2)

theorem pieces_agree_layer (k : ℕ) :
    let u := iterations c.action.run a s i
    let v := pieces_layer c a i u.1 k
    iterations c.action.run a s (i+k) = (v.1,u.2+v.2) := by
  induction k generalizing i with
  | zero => simp [pieces_layer]
  | succ k ih =>
    rw [show i + (k+1) = i+1+k by omega,ih]
    simp only [pieces_layer,iterations,Nat.add_assoc]

theorem run_all_layer (c : LayerDevice F) (a : Film F) (k : ℕ) :
    let u := c.input.run a
    let v := pieces_layer c a 0 u.1 k
    c.runAll.run (a,k) = (v.1,u.2+(1+v.2)) := by
  have p := pieces_agree_layer (c:=c) (a:=a) (s:=(c.input.run a).1) (i:=0) k
  rw [zero_add] at p
  simp only [LayerDevice.runAll,Code.run,p,iterations,zero_add]

def hook_layer (c : LayerDevice F) (r n k t : ℕ) :=
  k*(c.u+2) + c.B*(r+1)*(t+k*(n+1))

theorem hook_join_layer (c : LayerDevice F) (r n k t i : ℕ) :
    c.u+c.B*(r+1)*(t+(n+1))+2+hook_layer c r n k i = hook_layer c r n (k+1) (t+i) := by
  unfold hook_layer;ring

theorem hook_mono_layer {t j : ℕ} (c : LayerDevice F) (r n k : ℕ) (e : t ≤ j) :
    hook_layer c r n k t ≤ hook_layer c r n k j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right e _)) _

end

/-! Composition over any finite suffix. The visit certificate used for the amortized bound is obtained from the run on the same shortened inputs and copied pockets. -/
section
variable {c : LayerDevice F} {s' : Pocket F} {z' : Carried F}

theorem plays_tail_layer (u : LayerPlays a i x (d::ds)) :
    LayerPlays a (i+1) (hopBack x) ds := by
  cases u with | step _ _ _ b => exact b

theorem run_pieces_layer (c : LayerDevice F) (f : Formed n a) (p : LayerPlays a i x ds)
    (h : w.Available ρ a.2.1.2 s) (q : Dated x ds) (e : w.FitsSteps a.2.1.2 ds.length) :
    ∃ k, w.CheckedVisits c.g.ranked c.g.B ρ ds k ∧
      Denotes (destination x ds.length) n (pieces_layer c a i s ds.length).1 ∧
      (pieces_layer c a i s ds.length).2 ≤
        hook_layer c a.1.2 n ds.length (k+sideFee_layer c.g n x ds.length) := by
  induction ds generalizing U H D R x P ρ s i with
  | nil =>
    refine ⟨0,?_,fun v => (h v).map,Nat.zero_le _⟩
    rw [CheckedVisits]
  | cons d l ih =>
    cases q with
    | cons _ ties rest =>
      rw [List.length_cons,FitsSteps] at e
      obtain ⟨b,_,_⟩ := p.showing
      obtain ⟨v,z',k,t,u⟩ := w.short_run_layer c.g (h b) e.1 ties
      obtain ⟨j,r,jb⟩ := given_input_layer (c:=c) f w.state.root.data.length p b u.run
      unfold Returns at r
      simp only [List.length_cons,destination,pieces_layer,r]
      have y₀ := plays_tail_layer p
      cases l with
      | nil =>
        refine ⟨k,?_,denotes w.next.root.data.length u.map,?_⟩
        · rw [CheckedVisits]
          exact ⟨v,k,0,u.visit,rfl,Or.inl ⟨rfl,rfl⟩⟩
        have m := hook_mono_layer c a.1.2 n 1 (u.last.trans (Nat.add_le_add_left
          (side_last_layer c.g n x) _))
        refine le_trans ?_ m
        simpa only [pieces_layer,List.length_nil,hook_layer,one_mul,add_zero,add_assoc,add_left_comm,add_comm]
          using Nat.add_le_add_right jb 2
      | cons d' l =>
        obtain ⟨y⟩ := w.next.inspect rest.pos
        obtain ⟨s₀,t₀⟩ := u.later y
        obtain ⟨k',v₀,m',j'⟩ := ih (i:=i+1) y y₀ (y.resumed s₀) rest (e.2 y)
        refine ⟨k+k',?_,m',?_⟩
        · rw [CheckedVisits]
          exact ⟨v,k,k',u.visit,rfl,Or.inr ⟨y,v₀⟩⟩
        rw [side_step_layer _ _ _ w.positive y.positive]
        refine (Nat.add_le_add (Nat.add_le_add_right jb 2) j').trans ?_
        rw [hook_join_layer]
        exact hook_mono_layer _ _ _ _ ((Nat.add_le_add_right t₀ _).trans_eq (by ring))

/-! Full execution and all prefixes use the same program. The input restriction names just the physical data, not the states produced by the scan. -/
theorem playback_layer (c : LayerDevice F) (f : Formed n a) (p : LayerPlays a 0 x ds)
    (q : Dated x ds) (e : w.FitsSteps a.2.1.2 ds.length) :
    let y := c.runAll.run (a,ds.length)
    ∃ k, w.CheckedVisits c.g.ranked c.g.B (initialOrder x) ds k ∧
      Denotes ((tick^[ds.length]) x) n y.1 ∧
      y.2 ≤ c.u+c.A*(a.1.2+1)*(c.C*((n+1)*(x.1.1.1.1.1.2+1))+(n+1)) +
        (1+hook_layer c a.1.2 n ds.length (k+sideFee_layer c.g n x ds.length)) := by
  obtain ⟨s,t,y,m,z⟩ := w.beginning_layer c f p.showing
  obtain ⟨k,h,b,j⟩ := w.run_pieces_layer c f p (m _) q e
  rw [q.endpoint] at b
  unfold Returns at y
  simp only [run_all_layer,y]
  exact ⟨k,h,b,Nat.add_le_add z (Nat.add_le_add_left j _)⟩

theorem show_prefix_layer (c : LayerDevice F) (f : Formed n a) (p : LayerPlays a 0 x ds)
    (q : Dated x ds) (e : w.FitsSteps a.2.1.2 ds.length)
    (k : ℕ) (h : k ≤ ds.length) :
    Denotes ((tick^[k]) x) n (c.runAll.run (a,k)).1 := by
  obtain ⟨_,_,b,_⟩ := w.playback_layer c f (p.shorten k) (q.shorter k)
    (w.fits_mono e ((List.length_take_le k ds).trans h))
  rw [List.length_take,min_eq_left h] at b
  exact b

/-! Account for the fixed input adapters, copying, each guard, and the read multiplier. No dimension-dependent quantity enters the implementation constant. -/
def LayerDevice.rate (c : LayerDevice F) :=
  c.u+1+c.A*(c.C+1)+(c.u+2)+c.B*(c.g.B+(c.g.A+3*c.g.C)+1)

def spentOn_layer (c : LayerDevice F) (r n m k t : ℕ) :=
  c.u + c.A*(r+1)*(c.C*((n+1)*(m+1))+(n+1)) + (1+hook_layer c r n k t)

theorem spentOn_le_layer (c : LayerDevice F) (r n m k t l : ℕ)
    (y : (n+1)*(m+1) ≤ l) (h : k*(n+1) ≤ l)
    (b : t ≤ (c.g.B+(c.g.A+3*c.g.C))*l) :
    spentOn_layer c r n m k t ≤ (r+1)*(c.rate*l) := by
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
  · unfold spentOn_layer hook_layer;omega
  · unfold LayerDevice.rate;ring

end

end NR53.Front.Look

end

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
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : LayerEngine F}
variable {a : Film F}
variable {c : LayerDevice F} {s' : Pocket F} {z' : Carried F}


theorem spent_events_layer (c : LayerDevice F) (r n k t M N : ℕ) (x : Cabinet F)
    (b : t ≤ scanUnits n (c.g.B+(c.g.A+3*c.g.C)) (eventBudget n x M N k)) :
    spentOn_layer c r n x.1.1.1.1.1.2 k t ≤
    (r+1)*scanUnits n c.rate (eventBudget n x M N k) := by
  have p := (event_room n x M N k).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (units_room n _))
  refine spentOn_le_layer c _ _ _ _ _ _ ?_ ((Nat.le_add_right _ _).trans p) b
  rw [mul_comm (n+1)]
  refine le_trans ?_ ((Nat.le_add_left _ _).trans p)
  rw [mul_assoc 39]
  exact Nat.le_mul_of_pos_left _ (by decide)

end NR53.Front.Look

