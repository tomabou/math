import NR53.WideLabCursor
import NR53.WideLabSeed

/-! All writes in an event use the same pre-event snapshot. Even if a valid axis is listed repeatedly the final cursor equals one legal renewal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive.Wide
open Finset Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
variable {i j k l n t σ : ℕ} {G G₀ Z : Mem (Pile F)}
variable {u m h : ℕ} {q : Times} {z : Mem (Data F)} {g g₀ g' : Pile F}
  {p : Path F} {a : Rows F}
variable {A : Mem (Event F)} {e : Event F}
variable {x : Cabinet F} {prev : Mem Bool}
variable {c : Cursor F} {d : Directory F} {s : Survey F} {C : Mem (Cursor F)} {b : Block F}

theorem dispatched (d : Directory F) (s : Survey F) (G₀ : Mem (Pile F))
    (e : Event F) (C : Mem (Cursor F)) (i : ℕ) :
    let y := serve d s G₀ e C i
    (¬Mention e i ∧ y = C i) ∨
      ∃ k < e.2.1, (e.2.2 k).1 = true ∧ (e.2.2 k).2.1 = i ∧ y = renew d s G₀ e C k := by
  have h (t : ℕ) :
      let y := scan C (send d s G₀ e C) t i
      ((¬∃ k < t, (e.2.2 k).1 = true ∧ (e.2.2 k).2.1 = i) ∧ y = C i) ∨
        ∃ k < t, (e.2.2 k).1 = true ∧ (e.2.2 k).2.1 = i ∧ y = renew d s G₀ e C k := by
    induction t with
    | zero => exact Or.inl ⟨by simp,rfl⟩
    | succ t ih =>
      dsimp only at ih ⊢
      by_cases v : (e.2.2 t).1 = true ∧ (e.2.2 t).2.1 = i
      · right
        refine ⟨t,Nat.lt_succ_self _,v.1,v.2,?_⟩
        rw [scan,send,ite_eq_left v.1,v.2,store_same]
      have u : scan C (send d s G₀ e C) (t+1) i = scan C (send d s G₀ e C) t i := by
        rw [scan,send]
        split
        next a => exact store_other _ _ (fun b => v ⟨a,b.symm⟩)
        rfl
      rw [u]
      rcases ih with ⟨q,r⟩|⟨k,l,b,f,y⟩
      · refine Or.inl ⟨?_,r⟩
        rintro ⟨j,l,a⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp l with w|rfl
        · exact q ⟨_,w,a⟩
        exact v a
      exact Or.inr ⟨k,Nat.lt_succ_of_lt l,b,f,y⟩
  exact h e.2.1

theorem not_served (a : ¬Mention e i) :
    serve d s G₀ e C i = C i := by
  rcases dispatched d s G₀ e C i with x|⟨k,h,p,w,_⟩
  · exact x.2
  exact (a ⟨k,h,p,w⟩).elim

theorem current_size (d : Directory F) (s : Survey F) (g₀ : Pile F)
    (info : ℕ × ℕ) (i : ℕ) (c : Cursor F) :
    (current d s g₀ info i c).1.1 ≤ c.2.2.1.1+2 := by
  rw [current]
  split
  · exact gather_size .. 
  exact Nat.zero_le _

theorem serve_size (d : Directory F) (s : Survey F) (G₀ : Mem (Pile F))
    (e : Event F) (C : Mem (Cursor F)) (i : ℕ) :
    (serve d s G₀ e C i).2.2.1.1 ≤ (C i).2.2.1.1+2 := by
  rcases dispatched d s G₀ e C i with ⟨_,h⟩|⟨k,_,_,rfl,h⟩
  · rw [h];exact Nat.le_add_right _ _
  rw [h]
  exact current_size ..

/-! An unfinished block relates the physical stack to a prefix history and an exact interval in a shared row. Its header is all the executable program needs to begin the next block. -/
structure Buffered (A : Mem (Event F)) (n m σ h i : ℕ) (c : Cursor F)
    (g₀ g : Pile F) : Prop where
  live : c.1 = true
  bounded : c.2.1.1.2 < n
  start : c.2.1.2.1.1 ≤ (survey A σ).1.1
  offset : c.2.1.2.1.2 ≤ ((survey A σ).1.2 c.2.1.1.2).1
  early : Earlier (segment (survey A σ) c.2.1) (survey A σ).1.1
  delta : Sees (coefficient c.2.1) (survey A m).2.1 (singleValue c.2.1.2.2.1)
  trace : ∃ v : Pile F, Header c.2.2.2 v ∧
    History (dataRows (directory A n m)) (survey A m).2.2 m h i true c.2.2.1 g₀ v ∧
    materialize v i c.2.1 (segment (survey A σ) c.2.1) (survey A m).2.2 (survey A σ).1.1 = g

theorem Buffered.relax (w : Buffered A n m σ h i c g₀ g) (y : h ≤ t) :
    Buffered A n m σ t i c g₀ g := by
  obtain ⟨v,r,l,a⟩ := w.trace
  exact ⟨w.live,w.bounded,w.start,w.offset,w.early,w.delta,v,r,
    ⟨l.sorted,l.size.trans y,l.cold,l.trace⟩,a⟩

def Closed (A : Mem (Event F)) (n m h i : ℕ) (g₀ g : Pile F) (u : Path F × Pile F) :=
  Header u.2 g ∧ History (dataRows (directory A n m)) (survey A m).2.2 m h i true u.1 g₀ g

theorem Buffered.close_ok (w : Buffered A n m σ h i c g₀ g) (l : σ ≤ m) :
    Closed A n m (h+2) i g₀ g (close (directory A n m) (survey A σ) i c) := by
  obtain ⟨v,r,j,e⟩ := w.trace
  rw [← e]
  have q := indexed l w.bounded w.offset w.delta
  refine ⟨peek_header r ..,?_⟩
  simp only [close,gather_header r]
  exact gathered q j _

theorem shut_cold (r : g.2.2 = g₀.2.2) (A : Mem (Event F)) (n m h i : ℕ) :
    Closed A n m h i g₀ g (noPath F,g) := by
  have q := History.initial (dataRows (directory A n m)) (survey A m).2.2 m h i true g
  refine ⟨Header.refl _,q.sorted,q.size,q.cold,?_⟩
  intro k
  rw [part_zero (show (noPath F).1 = 0 from rfl)]
  exact congrFun r k

structure Covered (A : Mem (Event F)) (n m σ i : ℕ) (x : Cabinet F)
    (prev : Mem Bool) (c : Cursor F) (g₀ : Pile F) : Prop where
  status : c.1 = prev i
  cold : prev i = false → (thinPile (x.2 i)).2.2 = g₀.2.2
  hot : prev i = true →
    Buffered A n m σ (2*σ) i c g₀ (thinPile (x.2 i)) ∧
    c.2.1.1.2 = x.1.1.1.1.2.1 i ∧
    ((segment (survey A σ) c.2.1).1 = 0 →
      c.2.1.1.1 = c.2.1.1.2 ∧ c.2.1.2.2.1 = 0)

theorem Covered.current_ok (w : Covered A n m σ i x prev c g₀) (l : σ ≤ m)
    {u : ℕ × ℕ} (v : prev i = false → u = ((x.2 i).1,(x.2 i).2.1)) :
    Closed A n m (2*σ+2) i g₀ (thinPile (x.2 i))
      (current (directory A n m) (survey A σ) g₀ u i c) := by
  rw [current,w.status]
  cases h : prev i with
  | true => exact (w.hot h).1.close_ok l
  | false =>
    have e : ((u.1,u.2,g₀.2.2) : Pile F) = thinPile (x.2 i) := by
      rw [v h]
      exact Prod.ext rfl (Prod.ext rfl (w.cold h).symm)
    simp only [Bool.false_eq_true,ite_false,e]
    exact shut_cold (w.cold h) ..

/-! A hot axis receives the outgoing owner, the incoming key and precisely the physical scalar. An untouched hot axis continues its existing block. -/
structure Ready (A : Mem (Event F)) (n m σ i : ℕ) (x : Cabinet F)
    (c : Cursor F) (g₀ : Pile F) : Prop where
  active : Buffered A n m σ (2*σ+2) i c g₀ (thinPile (x.2 i))
  owner : c.2.1.1.2 = dest x i
  lastKey : key c.2.1 (segment (survey A σ) c.2.1).1 = x.1.1.1.1.2.1 i
  scalar : value c.2.1 (segment (survey A σ) c.2.1).1 = factorAt (contact x) i

theorem unchanged (e : ¬changeAt x i) :
    x.1.1.1.1.2.1 i = dest x i ∧ factorAt (contact x) i = 0 :=
  ⟨by_contra fun a => e (.inl a),by_contra fun a => e (.inr a)⟩

theorem continued (w : Covered A n m σ i x prev c g₀) (v : Shows x n prev (A σ))
    (l : i < n) (u : flags x i = true) (f : ¬Mention (A σ) i) :
    Ready A n m σ i x c g₀ := by
  have b : prev i = true := Bool.eq_true_of_not_eq_false
    (fun a => f (v.cover i l u (.inl a)))
  obtain ⟨r,s⟩ := unchanged (fun a => f (v.cover i l u (.inr a)))
  obtain ⟨a,d,y⟩ := w.hot b
  refine ⟨a.relax (Nat.le_add_right _ _),d.trans r,?_,?_⟩
  · rw [key]
    split
    next q => exact (y q).1.trans d
    exact d
  rw [value,s]
  split
  next q => exact (y q).2
  rfl

theorem empty_start (s : Survey F) (e : Event F) (k : ℕ) :
    (segment s (startBlock s e k)).1 = 0 := Nat.sub_self _

theorem renewed (v : Shows x n prev (A σ)) (p : Physical x n)
    (e : σ < m) (l : k < (A σ).2.1) (u : ((A σ).2.2 k).1 = true)
    (y : ((A σ).2.2 k).2.1 = i) (w : Covered A n m σ i x prev (C i) (G₀ i)) :
    Ready A n m σ i x (renew (directory A n m) (survey A σ) G₀ (A σ) C k) (G₀ i) := by
  subst i
  obtain ⟨a,_,d,f,r⟩ := v.listed k l u
  have t := empty_start (survey A σ) (A σ) k
  have j := w.current_ok e.le r
  refine ⟨⟨rfl,d.trans_lt (p.bounded _ a),le_rfl,le_rfl,?_,?_,?_⟩,d,?_,?_⟩
  · exact ⟨fun i q => (Nat.not_lt_zero i (q.trans_eq t)).elim,
      fun i q => (Nat.not_lt_zero i (q.trans_eq t)).elim⟩
  · exact delta_entry e l rfl rfl
  · exact ⟨_,j.1,j.2,materialize_begin t rfl⟩
  · simp only [renew,key,t,ite_true]
    simp only [startBlock,v.packet,now,thinData]
  simp only [renew,value,t,ite_true]
  exact f

theorem ready (v : Shows x n prev (A σ)) (p : Physical x n)
    (e : σ < m) (l : i < n) (u : flags x i = true)
    (w : Covered A n m σ i x prev (C i) (G₀ i)) :
    Ready A n m σ i x (serve (directory A n m) (survey A σ) G₀ (A σ) C i) (G₀ i) := by
  rcases dispatched (directory A n m) (survey A σ) G₀ (A σ) C i with ⟨f,h⟩|⟨k,r,q,y,h⟩
  · rw [h];exact continued w v l u f
  rw [h];exact renewed v p e r q y w

/-! Each physical event either appends the owner's timestamp to a block or advances its running length. The proof is independent of the number of axes sharing that clock. -/
theorem Ready.advance (w : Ready A n m σ i x c g₀) (v : Shows x n prev (A σ))
    (p : Physical x n) (e : σ < m) (l : i < n) (u : flags x i = true) :
    Buffered A n m (σ+1) (2*σ+2) i c g₀ (thinPile ((hopBack x).2 i)) := by
  have a := w.active
  obtain ⟨g,r,j,f⟩ := a.trace
  have q := (clock_prefix A (Nat.le_succ σ) c.2.1.1.2).1
  have t : 0 < (A σ).1.1 := v.duration.symm ▸ p.positive
  refine ⟨a.live,a.bounded,a.start.trans (Nat.le_add_right _ _),a.offset.trans q,
    ?_,a.delta,g,r,j,?_⟩
  · rw [gains_time]
    by_cases y : pushes (A σ) c.2.1.1.2
    · rw [segment_snoc y a.offset]
      exact a.early.push t σ
    rw [segment_same y];exact a.early.advance _
  rw [hot_cells v p l u,← w.owner,gains_time]
  by_cases y : pushes (A σ) c.2.1.1.2
  · rw [ite_eq_left y,segment_snoc y a.offset,materialize_push _ _ _ a.early,
      f,w.lastKey,w.scalar,handle_at A e]
  rw [ite_eq_right y,segment_same y,materialize_step a.early a.start,f]

theorem Ready.neutral (w : Ready A n m σ i x c g₀) (v : Shows x n prev (A σ))
    (l : i < n) (u : (segment (survey A (σ+1)) c.2.1).1 = 0) :
    c.2.1.1.1 = c.2.1.1.2 ∧ c.2.1.2.2.1 = 0 := by
  have y : ¬pushes (A σ) c.2.1.1.2 := by
    intro h
    rw [segment_snoc h w.active.offset] at u
    exact Nat.succ_ne_zero _ u
  rw [segment_same y] at u
  obtain ⟨r,s⟩ := unchanged (fun h => y ((v.trigger _).mpr ⟨i,l,h,w.owner.symm⟩))
  have a := w.lastKey
  have b := w.scalar
  rw [key,ite_eq_left u] at a
  rw [value,ite_eq_left u] at b
  exact ⟨a.trans (r.trans w.owner.symm),b.trans s⟩

theorem Covered.next (w : Covered A n m σ i x prev (C i) (G₀ i))
    (v : Shows x n prev (A σ)) (p : Physical x n) (e : σ < m) (l : i < n)
    (y : prev i = true → flags x i = true) :
    Covered A n m (σ+1) i (hopBack x) (flags x)
      (serve (directory A n m) (survey A σ) G₀ (A σ) C i) (G₀ i) := by
  cases z : flags x i with
  | false =>
    have b : prev i = false := Bool.eq_false_iff.mpr (fun h => by simpa [z] using y h)
    have q : ¬Mention (A σ) i := by
      rintro ⟨k,r,t,rfl⟩
      have j := (v.listed k r t).2.1
      simp [j] at z
    rw [not_served q]
    exact ⟨w.status.trans (b.trans z.symm),fun _ => (cold_cells p l z).trans (w.cold b),
      fun h => by simp [z] at h⟩
  | true =>
    have r := ready v p e l z w
    have a := r.advance v p e l z
    exact ⟨a.live.trans z.symm,fun h => by simp [z] at h,fun _ =>
      ⟨by rw [Nat.mul_succ];exact a,r.owner.trans (p.after i l z).symm,r.neutral v l⟩⟩

/-! Only mentioned axes can add path cells. The aggregate bound includes repeated mentions and entries for dead ports. -/
section

def volumeAt (n : ℕ) (C : Mem (Cursor F)) := ∑ i ∈ range n, (C i).2.2.1.1

open scoped Classical in
theorem volume_serve (n : ℕ) (d : Directory F) (s : Survey F) (G₀ : Mem (Pile F))
    (e : Event F) (C : Mem (Cursor F)) :
    volumeAt n (serve d s G₀ e C) ≤ volumeAt n C + 2*e.2.1 := by
  have a : ((range n).filter (Mention e)).card ≤ e.2.1 := by
    have q : (range n).filter (Mention e) ⊆ (range e.2.1).image (fun i => (e.2.2 i).2.1) := by
      intro i h
      obtain ⟨k,r,_,b⟩ := (mem_filter.mp h).2
      exact mem_image.mpr ⟨k,mem_range.mpr r,b⟩
    exact (card_le_card q).trans (card_image_le.trans (card_range _).le)
  calc
    _ ≤ ∑ i ∈ range n, ((C i).2.2.1.1 + if Mention e i then 2 else 0) := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact serve_size ..
      next w => rw [not_served w,Nat.add_zero]
    _ = volumeAt n C + ((range n).filter (Mention e)).card * 2 := by
      rw [sum_add_distrib,← sum_filter]
      simp [volumeAt]
    _ ≤ _ := by omega

theorem volume_offices (A : Mem (Event F)) (d : Directory F) (G₀ : Mem (Pile F))
    (n m : ℕ) :
    volumeAt n (offices A d G₀ m) ≤ 2*recordCost A m := by
  induction m with
  | zero =>
    change (∑ i ∈ range n, (0:ℕ)) ≤ _
    simp
  | succ m ih =>
    rw [offices_step]
    apply (volume_serve ..).trans
    unfold recordCost at ih ⊢
    rw [sum_range_succ,costOf]
    omega

end

/-! A receipt stores the width, number of events, sparse transcript, original projected stacks and final scalar information on the axes which never heated. -/
abbrev Receipt (F : Type) := (ℕ × ℕ) × Mem (Event F) × Mem (Pile F) × Mem (ℕ × ℕ)

def incoming (x : Cabinet F) : ℕ → Mem Bool
  | 0 => fun _ => false
  | t+1 => flags (hopBack^[t] x)

structure Realized (A : Mem (Event F)) (x : Cabinet F) (n m : ℕ)
    (info : Mem (ℕ × ℕ)) : Prop where
  steps : ∀ σ < m, Shows (hopBack^[σ] x) n (incoming x σ) (A σ)
  rest : ∀ i < n, incoming x m i = false →
    info i = (((hopBack^[m] x).2 i).1,((hopBack^[m] x).2 i).2.1)

def finish (n m : ℕ) (d : Directory F) (w : Walk F) (G₀ : Mem (Pile F))
    (info : Mem (ℕ × ℕ)) : TableArg F :=
  let u := fun i => current d w.1 (G₀ i) (info i) i (w.2 i)
  ((n,m),((2*m+2,dataRows d,tab (noPath F) n (fun i => (u i).1)),d.2.2),
    G₀,tab (blankPile F) n (fun i => (u i).2))

def issueReceipt (y : Receipt F) : TableArg F :=
  let d := directory y.2.1 y.1.1 y.1.2
  finish y.1.1 y.1.2 d (pass y.2.1 d y.2.2.1 y.1.2) y.2.2.1 y.2.2.2

theorem path_bound (n m : ℕ) (d : Directory F) (w : Walk F) (G₀ : Mem (Pile F))
    (info : Mem (ℕ × ℕ)) :
    volume n (finish n m d w G₀ info).2.1.1.2.2 ≤ volumeAt n w.2 + 2*n := by
  calc
    _ ≤ ∑ i ∈ range n, ((w.2 i).2.2.1.1+2) := by
      refine sum_le_sum fun i a => ?_
      simp only [finish,tab_in _ _ (mem_range.mp a)]
      exact current_size ..
    _ = _ := by rw [sum_add_distrib];simp [volumeAt,Nat.mul_comm]

theorem receipt_bound (y : Receipt F) :
    newNeed (issueReceipt y) ≤ 5*(y.1.1+recordCost y.2.1 y.1.2) := by
  obtain ⟨⟨n,m⟩,A,G₀,info⟩ := y
  let d := directory A n m
  have a := path_bound n m d (pass A d G₀ m) G₀ info
  have b : volumeAt n (pass A d G₀ m).2 ≤ 2*recordCost A m := volume_offices A d G₀ n m
  have v : d.1.1.1 + d.2.1.1 ≤ 2*recordCost A m := directory_size A n m
  have z := (survey_space A m n).2
  change n + m + (d.1.1.1+d.2.1.1) +
    volume n (finish n m d (pass A d G₀ m) G₀ info).2.1.1.2.2 ≤ 5*(n+recordCost A m)
  omega

end NR53.Front.Archive.Wide
