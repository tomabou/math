import NR53.UncutUniformTime
import NR53.VisitLength

/-! A deterministic long move from the initial sparse stacks and raw numerical array. The program and constant are chosen before all input dimensions, matrices and certificates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}

section
open Timeline

abbrev RankedGrid (F : Type) := Grid F × Mem ℕ

def arguments (z : Cabinet F) (n K N s : ℕ) (f : RankedGrid F) : Track.Launch F :=
  (((K,N),n,s),thin z,f)

def moveTime (δ : ℝ) (K N s T : ℕ) :=
  (((s*s:ℕ):ℝ)^δ) * ((portions K s T*(K*N)*(logFactor N)^3:ℕ):ℝ)

theorem moveTime_mono (δ : ℝ) (K N s : ℕ) {k t : ℕ} (p : k ≤ t) :
    moveTime δ K N s k ≤ moveTime δ K N s t := by
  unfold moveTime
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (portions_mono K s p)))) (by positivity)

def RealizesBound (σ : Cabinet F → ℕ) (δ : ℝ) (p : Code F (Track.Launch F) (Cabinet F × Grid F))
    (c : ℕ) : Prop :=
  ∀ {n K N s : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin n)} {z : Cabinet F} {f : Grid F} {ρ : Mem ℕ}
    {A C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
    {M : (Fin n → F) →ₗ[F] (Fin n → F)},
    Padding z.1.1.1.1.1.2 n K N s → Stacked R z P → Ordered n z → Track.Entry n z ρ →
    Uncut A root (piles n z) (Wedge.home R) D.B C M → Depicts z.1.1.1.1.1.2 C D.c f →
    ∃! r : (Cabinet F × Grid F) × ℕ, Returns p (arguments z n K N s (f,ρ)) r.1 r.2 ∧
      Completed A root z r.1 ∧ (r.2:ℝ) ≤ c * moveTime δ K N s (σ z)

theorem long_move_at (F : Type) [Field F] [DecidableEq F] (d : 0 < δ)
    (σ : Cabinet F → ℕ) (l : ∀ z, steps z ≤ σ z) :
    ∃ (p : Code F (Track.Launch F) (Cabinet F × Grid F)) (c : ℕ), 0 < c ∧ RealizesBound σ δ p c := by
  obtain ⟨J⟩ := issuer F
  let I := {a : Track F // Timeline.Full J a}
  obtain ⟨p,c,h⟩ := Track.regular (A₃:=fun i : I => i.val) d (J:=J) (fun i => i.property)
  refine ⟨p,c+1,Nat.succ_pos _,?_⟩
  intro n K N s U H inst D R P z f ρ A C root M x y o b q g
  obtain ⟨k,Q,v,r⟩ := Timeline.completed J x y o b q g
  have w := h ⟨_,v⟩
  refine ⟨p.run (arguments z n K N s (f,ρ)),⟨rfl,?_,?_⟩,fun _ e => Eq.symm e.1⟩
  · exact w.1.symm ▸ r
  · have eq : steps z = k := v.measured
    have p : k ≤ σ z := eq ▸ l z
    have m : moveTime δ K N s k ≤ moveTime δ K N s (σ z) := moveTime_mono δ K N s p
    exact w.2.trans (mul_le_mul (Nat.cast_le.mpr (Nat.le_succ _)) m
      (by change 0 ≤ moveTime δ K N s k; unfold moveTime; positivity) (by positivity))

theorem long_move_events (F : Type) [Field F] [DecidableEq F] (d : 0 < δ) :
    ∃ (p : Code F (Track.Launch F) (Cabinet F × Grid F)) (c : ℕ), 0 < c ∧ RealizesBound steps δ p c := by
  exact long_move_at F d steps (fun _ => le_rfl)

end

/-! A row below the active rectangle receives only the column transformation. It is read by none of the clock or guide routines. -/
namespace Extra
variable {i₄ j₄ k₄ : ℕ} {v₄ : Fin n → F} {f₄ : Grid F}

def At (i : ℕ) (v : Fin n → F) (f : Grid F) : Prop :=
  ∀ j : Fin n, f i (j.val+1) = v j

theorem scalar (a : Held.FixedSources m d) (b : Held.FixedSources n d)
    (u : m ≤ i₄) (v : j₄ < n) :
    values (both t m d) f (m+n) i₄ j₄ = f i₄ j₄ + (d j₄).2 * f i₄ (d j₄).1 := by
  rw [both,second_values]
  let G := values (linePass t true d) f m
  change atDir (values (linePass t false d) G n) false j₄ i₄ = _
  rw [pass_value b le_rfl,ite_eq_left v]
  change atDir G true i₄ j₄ + (d j₄).2 * atDir G true i₄ (d j₄).1 = _
  unfold G
  rw [pass_value a le_rfl,pass_value a le_rfl,ite_eq_right (not_lt.mpr u),ite_eq_right (not_lt.mpr u)]
  rfl

theorem on_row (a : Directions m α c d) (h : m ≤ n)
    (l : m+1 ≤ i₄) (q : At i₄ v₄ f) :
    At i₄ (fun i => v₄ i + c i * v₄ (α i))
      (values (both t (m+1) d) f (m+1+(n+1))) := by
  intro j
  rw [scalar (a.rows h) a.cols l (Nat.succ_lt_succ j.isLt),a.entry]
  by_cases e : c j = 0 <;> simp [pointer,e,q _]

theorem pull (w : Look R z P) (v : Fin n → F) :
    (fun i => v i + closing w i * v (w.guide.stage.pin i)) = w.guide.pullRow v := by
  funext i
  change _ = v ⬝ᵥ w.guide.vec i
  rw [w.guide.coeff_pin,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,closing]
  simp [sub_eq_add_neg]

/-! Tracking a paid auxiliary row through both segments of a physical stop, including all neutral migrations. -/
theorem enter (w : Look R z P) (q : At i₄ v₄ f) (l : z.1.1.1.1.1.2+1 ≤ i₄)
    (h : Denotes z n b₁) (v : Held.Frame F) (a : Bands.Ordered n z) :
    let c := control z v b₁
    At i₄ (w.guide.pullRow v₄) (values (requestTape t c) f (leading c)) := by
  have y := crossing_before w h v a
  have e : values (beforePart t (control z v b₁)) f (cutSize (control z v b₁)) = f := by
    rw [beforePart,cutSize,(local_eq h v).1,(local_eq h v).2]
    exact (section_ok y.refines y.fine y.coarse).values
  dsimp only [requestTape,leading]
  rw [second_values,e,inwardSteps,two_eq,(local_eq h v).1,stops_eq h]
  rw [← pull w]
  exact on_row (enter_correct w h v) w.state.root.data.bound l q

theorem leave (w : Look R z P) (q : At i₄ v₄ f) (l : z.1.1.1.1.1.2+1 ≤ i₄)
    (h : Denotes z n b₁) (v : Held.Frame F) (r : ∀ i : Fin n, r₀ i.val = topValues z i.val)
    (a : Bands.Ordered n z) :
    At i₄ (w.peel.ray v₄)
      (values (resumeTape t (backInput z v b₁ r₀) (owners (hopBack z))) f
        (trailing (control z v b₁))) := by
  have y := crossing_after w h v a
  have e (B : Grid F) : values (afterPart t (control z v b₁) (owners (hopBack z))) B
      (cutSize (control z v b₁)) = B := by
    rw [afterPart,cutSize,(local_eq h v).1,(local_eq h v).2]
    exact (section_ok y.refines y.fine y.coarse).values
  rw [resumeTape,show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,trailing,second_values,e,
    outwardSteps,show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,two_eq,
    (local_eq h v).1,stops_eq h]
  have d : w.peel.ray v₄ =
      fun i => v₄ i + w.peel.coeff i * v₄ (w.guide.stage.pin i) :=
    funext (w.peel.ray_at v₄)
  rw [d]
  exact on_row (leave_correct w h v r) w.state.root.data.bound l q

theorem together (e : Batch R z P) (r : k₄ < z.1.2.1)
    (l : z.1.1.1.1.1.2+1 ≤ i₄) (q : At i₄ (trialRow n z.1 k₄) f) :
    At i₄ (trialRow n (hopBack z).1 k₄) (values (e.tape J t) f e.size) := by
  have b := J.agrees t z e.source e.pocket e.head
  rw [e.seen.trial k₄ r,Batch.tape,Batch.size,b.values le_rfl]
  unfold traceTape eventTape spanOf
  rw [show (backInput z e.source e.pocket e.head).1 = control z e.source e.pocket by rfl,second_values]
  exact leave e.seen (enter e.seen q l e.cut e.source e.order) l e.cut e.source e.known e.order

/-! An arbitrary number of additional rows is carried through exactly the same sequence of issued instructions. -/
def addr (z : Cabinet F) (k : ℕ) := z.1.1.1.1.1.2 + 1 + k

def Auxiliary (n : ℕ) (z : Cabinet F) (f : Grid F) : Prop :=
  ∀ k < z.1.2.1, At (addr z k) (trialRow n z.1 k) f

def Space (z : Cabinet F) (K : ℕ) := addr z z.1.2.1 ≤ K

theorem one (e : Batch R z P) (q : Auxiliary n z f) :
    Auxiliary n (hopBack z) (values (e.tape J t) f e.size) :=
  fun k r => together e r (Nat.le_add_right _ _) (q k r)

theorem all (d : Chain J R z P t Q l k₀ fee) (q : Auxiliary n z f) :
    Auxiliary n (hopBack^[k₀] z) (values Q f l) := by
  induction d generalizing f with
  | done => exact q
  | @step _ _ _ _ _ _ _ t _ _ _ _ e _ ih =>
    rw [Function.iterate_succ_apply,second_values]
    exact ih (one e q)

theorem count (z : Cabinet F) (k : ℕ) :
    (hopBack^[k] z).1.2.1 = z.1.2.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih

theorem space_end (x : Space z K₀) (k : ℕ) : Space (hopBack^[k] z) K₀ := by
  unfold Space addr
  rw [Timeline.dims,count]
  exact x

theorem presented {ρ : Mem ℕ} (d : Chain J R z P 0 Q l k₀ fee) (q : Auxiliary n z f)
    (x : Space z K₀) (v : Timeline.Full J (Timeline.track z n K₀ N₀ s₀ k₀ Q f ρ)) :
    Auxiliary n (conclude z) (Timeline.track z n K₀ N₀ s₀ k₀ Q f ρ).unload := by
  let a := Timeline.track z n K₀ N₀ s₀ k₀ Q f ρ
  have e : hopBack^[k₀] z = conclude z := v.complete
  have p := all d q
  have u := space_end x k₀
  have c : n+1 ≤ N₀ := v.fit.cols
  rw [e,show l = a.pos a.stops from d.duration.2] at p
  rw [e] at u
  intro k r j
  have m : addr (conclude z) k < K₀ :=
    (Nat.add_lt_add_left r _).trans_le u
  exact (v.toSound.read_end m ((Nat.succ_lt_succ j.isLt).trans_le c)).trans (p k r j)

/-! Reading a canonical array of trial rows from the last physical table recovers the entire logical block used by the original verdict. -/
section

def strip (n m r : ℕ) (f : Grid F) :=
  rectangle r n (fun i j => f (m+1+i) (j+1))

theorem last_rect (z : Cabinet F) :
    ∃ g, (hopBack z).1.2.2 = rectangle (hopBack z).1.2.1 (hopBack z).1.1.1.1.1.1 g :=
  ⟨_,rfl⟩

theorem extract (x : Auxiliary n z f) (l : z.1.1.1.1.1.1 = n)
    (q : ∃ g, z.1.2.2 = rectangle z.1.2.1 z.1.1.1.1.1.1 g) :
    strip n z.1.1.1.1.1.2 z.1.2.1 f = z.1.2.2 := by
  obtain ⟨g,b⟩ := q
  rw [l] at b
  funext i j
  by_cases r : i < z.1.2.1
  · by_cases e : j < n
    · rw [strip,rectangle_in _ r e]
      exact x i r ⟨j,e⟩
    rw [strip,b]
    simp only [rectangle,tab,r,e,ite_false,ite_true]
  rw [strip,b]
  simp only [rectangle,tab,r,ite_false]

abbrev Answer (F : Type) := Cabinet F × Grid F
def block (n m r L : ℕ) (a : Answer F) : Trials.Block F :=
  ((r,n),strip n m r a.2,a.1.1.1.1.2,a.1.1.1.2.1,L)

def readout (n m r L : ℕ) (a : Answer F) := Trials.report (block n m r L a)

open Timeline
variable {a₃ : Track F}

theorem not_empty (h : Timeline.Full J a₃) : 0 < a₃.stops := by
  have y := h.finished
  have z := h.entry.positive
  by_contra! l
  rw [Nat.eq_zero_of_le_zero l,Function.iterate_zero_apply] at y
  omega

theorem block_eq (h : Timeline.Full J a₃) (q : Auxiliary a₃.wide (conclude a₃.start) a₃.unload)
    (L : ℕ) :
    block a₃.wide a₃.top a₃.start.1.2.1 L a₃.reportAtEnd =
      endBlock a₃.wide L (conclude a₃.start).1 := by
  let w := conclude a₃.start
  have v : ∃ g, w.1.2.2 = rectangle w.1.2.1 w.1.1.1.1.1.1 g := by
    unfold w
    rw [← h.complete]
    have l := not_empty h
    cases e : a₃.stops with
    | zero => omega
    | succ k => rw [Function.iterate_succ_apply'];exact last_rect _
  have r : w.1.2.1 = a₃.start.1.2.1 := by
    unfold w;rw [← h.complete,count]
  have d : w.1.1.1.1.1 = a₃.start.1.1.1.1.1 := by
    unfold w;rw [← h.complete,dims]
  have k := extract q ((congrArg Prod.fst d).trans h.toSound.axes) v
  change strip _ w.1.1.1.1.1.2 w.1.2.1 _ = w.1.2.2 at k
  rw [r,d] at k
  rw [block,endBlock,Track.reportAtEnd,Track.top]
  unfold w at r
  simp only [k,r]
  rfl

theorem readout_eq (h : Timeline.Full J a₃) (q : Auxiliary a₃.wide (conclude a₃.start) a₃.unload)
    (L : ℕ) :
    readout a₃.wide a₃.top a₃.start.1.2.1 L a₃.reportAtEnd = verdict a₃.start L := by
  rw [readout,block_eq h q,verdict,h.toSound.axes]

end

end Extra

end Uncut

end NR53.Phys
