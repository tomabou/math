import NR53.CueFlat
import NR53.CueAction
import NR53.SealNext
import NR53.CueRate
import NR53.BundleBatchRun
import NR53.BundleReachCover
import NR53.BundleScanLimits
import NR53.CueSilent

/-! It suffices to cover the nonzero off-diagonal corrections. The input may also name ordinary unmodified primaries. -/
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
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}

structure CoversBends (s : Pause F) (n : ℕ) (d : Ids) : Prop where
  bound : ∀ k, Reserve.occurs d k → k < n
  seen : ∀ i : Fin n, Cue.bent s.1.1.1 i.val = true → Reserve.occurs d i.val

def cueAt (s : Pause F) (x : Cabinet F) := Cue.read s.1.1.1 (contact (hopBack x))
def cues (n : ℕ) (s : Pause F) (x : Cabinet F) (d : Ids) :=
  Cue.collect (s.1.1.1,contact (hopBack x),n,d)

theorem Scanned.stamp_of (p : Scanned u s d₀ T t e j m l) (i : Fin n) :
    whenOn s.1.1.1 i.val = if d₀.L.used i then d₀.order i else 0 := by
  obtain ⟨_,f⟩ := p.complete.2.1
  rw [whenOn,f.frontier]
  exact w.splice_stamp f.mixed i

theorem Scanned.stamp_pos (p : Scanned u s d₀ T t e j m l) (i : Fin n) :
    0 < whenOn s.1.1.1 i.val ↔ d₀.L.used i := by
  obtain ⟨_,f⟩ := p.complete.2.1
  rw [p.stamp_of]
  exact ⟨fun e => by_contra fun z => by rw [ite_eq_right z] at e;omega,
    fun h => by rw [ite_eq_left h];exact Nat.zero_lt_of_lt (w.splice_order f.mixed i h)⟩

theorem active_flag (i : Fin n) :
    oldAt (contact (hopBack x)) i.val = true ↔ y.guide.active i :=
  y.setup_old 0 i

theorem bent_bits (s : Pause F) (k : ℕ) :
    Cue.bent s.1.1.1 k = true ↔
      (s.1.1.1.2.2 k).2 ≠ 0 ∧ (s.1.1.1.2.2 k).1 ≠ k := by
  simp [Cue.bent]

theorem Scanned.bent_slot (p : Scanned u s d₀ T t e j m l)
    (b : Cue.bent s.1.1.1 i.val = true) :
    d₀.L.used i ∧ ∃ j : Fin n, (s.1.1.1.2.2 i.val).1 = j.val ∧ i ≠ j ∧ d₀.L.v i j ≠ 0 := by
  obtain ⟨_,f⟩ := p.complete.2.1
  obtain ⟨h,a⟩ := (bent_bits _ _).mp b
  have r : d₀.L.used i := by
    by_contra q
    rw [(f.slips i).2 q] at h
    exact h rfl
  obtain ⟨j,z,y⟩ := (f.slips i).1 r
  have t : i ≠ j := fun e => a (z.trans (congrArg Fin.val e.symm))
  exact ⟨r,j,z,t,aux_appears y t h⟩

/-! An inactive written primary always has a nonzero correction. Otherwise its bare axis would vanish on the entire active set. -/
theorem Scanned.bent_of (p : Scanned u s d₀ T t e j m l)
    (h : d₀.L.used i) (d : i ≠ i') (a : d₀.L.v i i' ≠ 0) :
    Cue.bent s.1.1.1 i.val = true ∧ (s.1.1.1.2.2 i.val).1 = i'.val := by
  obtain ⟨_,f⟩ := p.complete.2.1
  obtain ⟨z,q,h'⟩ := (f.slips i).1 h
  have y : z = i' := by
    by_contra b
    exact a (by simp [h',Skew.axis,d.symm,Ne.symm b])
  subst z
  exact ⟨(bent_bits _ _).mpr ⟨fun b => a (by simp [h',b,Skew.axis,d.symm]),
    fun g => d (Fin.ext (g.symm.trans q))⟩,q⟩

theorem Scanned.inactive_bends (p : Scanned u s d₀ T t e j m l)
    (h : d₀.L.used i) (a : ¬y.guide.active i) :
    Cue.bent s.1.1.1 i.val = true := by
  obtain ⟨_,_,_,r⟩ := p.complete.1
  have z := w.scan_sealed c.ranked c.schedule y r
  by_contra q
  have b : d₀.L.v i = 0 := y.guide.determined (z.space _ h) fun k g =>
    by_contra fun l => q (p.bent_of h (fun t => a (t ▸ g)) l).1
  have g := (w.scan_good c.ranked c.schedule y.res r).1.frame.sparse.lead h
  rw [b,Pi.zero_apply] at g
  exact zero_ne_one g

theorem Scanned.gift (p : Scanned u s d₀ T t e j m l) :
    Cue.Grants (cueAt s x i.val) i'.val ↔ y.guide.active i' ∧ d₀.L.used i ∧
      i ≠ i' ∧ d₀.L.v i i' ≠ 0 := by
  rw [cueAt,Cue.grants_iff,active_flag y]
  constructor
  · rintro ⟨b,q,r⟩
    obtain ⟨h,k,v,l,a⟩ := p.bent_slot b
    have t : k = i' := Fin.ext (v.symm.trans r)
    subst k; exact ⟨q,h,l,a⟩
  rintro ⟨a,b,q,r⟩
  have z := p.bent_of b q r
  exact ⟨z.1,a,z.2⟩

/-! The two lists are complete and exact for the sparse normalization; only bend witnesses require enumeration. -/
def GrantsAt (s : Pause F) (x : Cabinet F) (src : Ids) (k : ℕ) :=
  ∃ j, Reserve.occurs src j ∧ Cue.Grants (cueAt s x j) k

def DropsAt (s : Pause F) (x : Cabinet F) (src : Ids) (k : ℕ) :=
  ∃ j, Reserve.occurs src j ∧ Cue.Retires (cueAt s x j) k

theorem Scanned.granted (p : Scanned u s d₀ T t e j m l) (h : CoversBends s n src) :
    GrantsAt s x src k ↔ k ∈ axes (extrasOf y d₀) := by
  constructor
  · rintro ⟨a,r,v⟩
    let b : Fin n := ⟨a,h.bound a r⟩
    obtain ⟨c,_,q⟩ := (Cue.grants_iff _ _).mp v
    obtain ⟨_,i,y₀,_,_⟩ := p.bent_slot (i:=b) c
    have f : i.val = k := y₀.symm.trans q
    have g : Cue.Grants (cueAt s x b.val) i.val := f.symm ▸ v
    obtain ⟨w,g,m,d⟩ := (p.gift y (i:=b) (i':=i)).mp g
    exact mem_image.mpr ⟨i,(extra_iff y).mpr ⟨w,b,g,m,d⟩,f⟩
  intro a
  obtain ⟨i,t,rfl⟩ := mem_image.mp a
  obtain ⟨b,v,r,k,q⟩ := (extra_iff y).mp t
  exact ⟨_,h.seen v (p.bent_of r k q).1,(p.gift y).mpr ⟨b,r,k,q⟩⟩

theorem Scanned.dropped (p : Scanned u s d₀ T t e j m l) (h : CoversBends s n src) :
    DropsAt s x src k ↔ k ∈ axes (dropList y d₀) := by
  constructor
  · rintro ⟨a,r,v⟩
    rcases (Cue.retires_iff _ _).mp v with ⟨b,c,rfl⟩|⟨g,m⟩
    · let i : Fin n := ⟨a,h.bound a r⟩
      have q := (p.bent_slot (i:=i) b).1
      exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,q⟩,
        fun u => c ((active_flag y i).mpr ((stay_iff y).mp u).1)⟩,rfl⟩
    obtain ⟨i,l,rfl⟩ := mem_image.mp ((p.granted y h).mp ⟨a,r,g⟩)
    exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(p.stamp_pos i).mp m⟩,
      fun u => (mem_sdiff.mp u).2 l⟩,rfl⟩
  intro a
  obtain ⟨i,t,rfl⟩ := mem_image.mp a
  obtain ⟨b,u⟩ := mem_sdiff.mp t
  have l := (mem_filter.mp b).2
  by_cases q : y.guide.active i
  · have d : i ∈ extrasOf y d₀ := by_contra fun z =>
      u (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,q⟩,z⟩)
    obtain ⟨j,r,h⟩ := (p.granted y h).mpr ((coord i).mpr d)
    exact ⟨_,r,(Cue.retires_iff _ _).mpr (.inr ⟨h,(p.stamp_pos i).mpr l⟩)⟩
  have e := p.inactive_bends y l q
  exact ⟨_,h.seen i e,(Cue.retires_iff _ _).mpr (.inl ⟨e,mt (active_flag y i).mp q,rfl⟩)⟩

/-! Each winning position is a present use of the target. It is no later than either the primary occurrence or the current secondary occurrence. -/
section

def anchorOf (s : Pause F)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (i : Fin n) :=
  (v.order i,Log.handle (fileOf s) i)

include y
theorem Scanned.earlier (p : Scanned u s d₀ T t e j m l)
    (g : Cue.Grants (cueAt s x i.val) i'.val) :
    let a := Cue.point (cueAt s x i.val)
    (a = anchorOf s d₀ i ∨ d₀.L.used i' ∧ a = anchorOf s d₀ i') ∧
    a.1 ≤ d₀.order i ∧ (d₀.L.used i' → a.1 ≤ d₀.order i') := by
  have r := ((p.gift y).mp g).2.1
  have z := (p.stamp_pos i').mpr
  have f := Cue.point_read s.1.1.1 (contact (hopBack x)) g
  rw [cueAt,f,Cue.earlier,p.stamp_of i,ite_eq_left r]
  by_cases k : d₀.L.used i'
  · have y := z k
    rw [p.stamp_of i',ite_eq_left k] at y ⊢
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    split
    next t => exact ⟨.inr ⟨k,rfl⟩,t.2.le,fun _ => le_rfl⟩
    next t => exact ⟨.inl rfl,le_rfl,fun _ => le_of_not_gt fun l => t ⟨y,l⟩⟩
  rw [p.stamp_of i',ite_eq_right k]
  exact ⟨.inl rfl,le_rfl,fun e => (k e).elim⟩

theorem Scanned.bound_early (p : Scanned u s d₀ T t e j m l)
    (g : Cue.Grants (cueAt s x i.val) i'.val) :
    (Cue.point (cueAt s x i.val)).1 < n+2 := by
  obtain ⟨_,_,_,z⟩ := p.complete.1
  exact (p.earlier y g).2.1.trans_lt
    (w.used_time c.ranked c.schedule y z ((p.gift y).mp g).2.1)

theorem Scanned.lower_early (p : Scanned u s d₀ T t e j m l)
    (g : Cue.Grants (cueAt s x i.val) i'.val) :
    ∃ k ∈ writtenSet d₀.L, Cue.point (cueAt s x i.val) = anchorOf s d₀ k ∧
      y.guide.startRank d₀.L d₀.order i' ≤ d₀.order k := by
  obtain ⟨_,_,_,z⟩ := p.complete.1
  obtain ⟨_,q,_,r⟩ := (p.gift y).mp g
  rcases (p.earlier y g).1 with h|⟨a,h⟩
  · have t := y.guide.same_point (w.scan_sealed c.ranked c.schedule y z).toLedger q r
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,q⟩,h,y.guide.startRank_le q t (.inr r)⟩
  exact ⟨i',mem_filter.mpr ⟨mem_univ _,a⟩,h,y.guide.startRank_le a rfl (.inl rfl)⟩

end

/-! The sparse fold returns exactly the two queues and the true original handles of their first references. -/
theorem Scanned.positioned (p : Scanned u s d₀ T t e j m l) (h : CoversBends s n src) :
    BoundaryMap y d₀ s (cues n s x src).2.2.2 := by
  intro i a
  obtain ⟨l,r,g⟩ := (p.granted y h).mpr ((coord i).mpr a)
  let v : Fin n := ⟨l,h.bound l r⟩
  obtain ⟨⟨q,b,k,t⟩,z⟩ := Cue.best r g (p.bound_early y (i:=v) g)
  let j' : Fin n := ⟨q,h.bound q b⟩
  obtain ⟨j,u,f,d⟩ := p.lower_early y (i:=j') k
  have w₁ : Cue.choice (cues n s x src) i.val = anchorOf s d₀ j := t.trans f
  refine ⟨j,u,congrArg Prod.snd w₁,le_antisymm ?_ d⟩
  have z' (q : Fin n) (m : Reserve.occurs src q.val) (y₀ : Cue.Grants (cueAt s x q.val) i.val) :
      d₀.order j ≤ (Cue.point (cueAt s x q.val)).1 :=
    (congrArg Prod.fst w₁).symm.trans_le (z q.val m y₀)
  obtain ⟨o,k,u',m',e⟩ := (extra_iff y).mp a
  obtain ⟨_,_,_,a'⟩ := p.complete.1
  have l := y.guide.same_point (w.scan_sealed c.ranked c.schedule y a').toLedger u' e
  apply le_csInf (show {t | ∃ j, d₀.L.used j ∧ y.guide.point j = y.guide.point i ∧
    (j = i ∨ d₀.L.v j i ≠ 0) ∧ d₀.order j = t}.Nonempty from ⟨_,k,u',l,.inr e,rfl⟩)
  rintro _ ⟨z,q,_,c,rfl⟩
  by_cases e : z = i
  · subst z
    exact (z' v r g).trans ((p.earlier y (i:=v) g).2.2 q)
  have y₁ := c.resolve_left e
  have p₁ := (p.gift y (i:=z) (i':=i)).mpr ⟨o,q,e,y₁⟩
  exact (z' z (h.seen z (p.bent_of q e y₁).1) p₁).trans (p.earlier y p₁).2.1

theorem Scanned.queues (p : Scanned u s d₀ T t e j m l) (h : CoversBends s n src) :
    let v := cues n s x src
    Queued y d₀ s v.1 v.2.1 v.2.2.2 ∧ v.1.1 ≤ 2*src.1 ∧ v.2.1.1 ≤ src.1 := by
  obtain ⟨e,g,q⟩ := Cue.outputs (cueAt s x) n src
  exact ⟨⟨Finset.ext fun _ => (e _).trans (p.dropped y h),
    Finset.ext fun _ => (g _).trans (p.granted y h),p.positioned y h⟩,q⟩

/-! From any list covering the nonzero corrections, compute the complete normalized order in place at a charge proportional to that list and the square of the height. -/
def issueAt (n : ℕ) (x : Cabinet F) (s : Pause F) (a : Ids) : Cue.Work F :=
  (x.1.1.1.1.1.2,s.1.1.1,contact (hopBack x),n,a)

/-! The terminal adjacency records cover all directions requiring a change of rank. -/
section

theorem Scanned.bent_degree (p : Scanned u s d₀ T t e j m l)
    (b : Cue.bent s.1.1.1 i.val = true) : 0 < Reserve.degree s.1.2.1 (i.val+1) := by
  obtain ⟨h,j,_,n₀,f⟩ := p.bent_slot b
  obtain ⟨_,q⟩ := p.buffer
  have z : Reserve.Covers w.afterData s.1.2.1 d₀.L i (Skew.axis F i) :=
    w.registered_raw c.notices q.lists q.reached q.ready (q.ready i h)
  by_contra e
  have b₁ : w.afterData.c i = 0 :=
    by_contra fun d => e (degree_pos (z.base (by rw [axis_dot];exact d)))
  have b₂ : ∀ j, d₀.L.used j → (Matrix.mulVec w.afterData.B (d₀.L.v j)) i = 0 :=
    fun j l => by_contra fun d => e (degree_pos (z.used j l (by rw [axis_dot];exact d)))
  apply f
  rw [(q.reached.silent_at b₁ b₂).2 h]
  exact Pi.single_eq_of_ne n₀.symm _

def recordIds (c : w.ScanEnv) (s : Pause F) :=
  (nearbyList x.1.1.1.1.1.2 c.events s.1.2.1).1

theorem Scanned.included (p : Scanned u s d₀ T t e j m l)
    (b : Cue.bent s.1.1.1 i.val = true) : Reserve.occurs (c.recordIds s) i.val := by
  obtain ⟨z,_,_,_,_,_,_,_,q,_⟩ := p.history
  exact nearby_listed n (z.support.trans q.index) i (p.bent_degree b)

include y in
theorem Scanned.short (p : Scanned u s d₀ T t e j m l) :
    (c.recordIds s).1 ≤ 6*c.events.1 + 12*ratePairs n x := by
  have h := p.fans y
  apply (nearby_size _ _ ((Reserve.seed_more ..).trans p.complete.2.2.2)).trans
  unfold lastMass at h
  omega

end

end NR53.Front.Look.ScanEnv
