import NR53.CueAction
import NR53.PinPolicy
import NR53.StrandSupport
import NR53.SpliceProbeEntry
import NR53.ReserveAdmit
import NR53.PinGuide

/-! Take the greatest index for each ballot, retaining the one-based convention used by the dense pass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}

def raiseAt (a : Mem ℕ) (k i : ℕ) (ok : Bool) :=
  if ok && decide (a k < i+1) then store a k (i+1) else a

theorem raise_gt (a : Mem ℕ) (k i j : ℕ) (ok : Bool) (m : ℕ) :
    m < raiseAt a k i ok j ↔ m < a j ∨ ok = true ∧ k = j ∧ m ≤ i := by
  by_cases e : k = j
  · subst j
    rw [raiseAt]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    split
    · rw [store_same];simp_all; omega
    cases ok <;> simp_all; omega
  rw [raiseAt]
  split
  · rw [store_other _ _ (Ne.symm e)];simp [e]
  simp [e]

def tally (key : Mem ℕ) (ok : Mem Bool) :=
  Tape.fold (fun a i => raiseAt a (key i) i (ok i)) (fun _ => 0)

theorem tally_gt (d : Ids) (key : Mem ℕ) (ok : Mem Bool) (k m : ℕ) :
    m < tally key ok d k ↔
      ∃ i, occurs d i ∧ ok i = true ∧ key i = k ∧ m ≤ i := by
  rcases d with ⟨u,f⟩
  induction u with
  | zero => simp [tally,Tape.fold,scan,occurs]
  | succ u ih =>
    have w (i) : occurs (u+1,f) i ↔ occurs (u,f) i ∨ f u = i :=
      Nat.exists_lt_succ_right
    change m < raiseAt (tally key ok (u,f)) (key (f u)) (f u) (ok (f u)) k ↔ _
    simp only [raise_gt,ih,w,or_and_right,exists_or,exists_eq_left']

theorem bucket_gt (key : Mem ℕ) (ok : Mem Bool) (n k m : ℕ) :
    m < bucket key ok n k ↔ ∃ i < n, ok i = true ∧ key i = k ∧ m ≤ i := by
  induction n with
  | zero => simp [bucket,scan]
  | succ n ih =>
    change m < (if ok n then store (bucket key ok n) (key n) (n+1) else bucket key ok n) k ↔ _
    rw [Nat.exists_lt_succ_right]
    by_cases p : ok n ∧ key n = k
    · rw [ite_eq_left p.1,p.2,store_same]
      constructor
      · exact fun h => .inr ⟨p.1,rfl,Nat.le_of_lt_succ h⟩
      rintro (⟨i,h,_,_,y⟩|⟨_,_,y⟩) <;> omega
    have b : ¬(ok n ∧ key n = k ∧ m ≤ n) := fun q => p ⟨q.1,q.2.1⟩
    rw [or_iff_left b]
    split
    next h => rw [store_other _ _ (fun e => p ⟨h,e.symm⟩)];exact ih
    exact ih

theorem tally_eq {r p : Mem ℕ} {v w : Mem Bool}
    (h : ∀ i, (occurs d i ∧ v i ∧ r i = k) ↔ (i < n ∧ w i ∧ p i = j)) :
    tally r v d k = bucket p w n j := by
  have v₀ (m : ℕ) : m < tally r v d k ↔ m < bucket p w n j := by
    rw [tally_gt,bucket_gt]
    exact exists_congr (fun i => by rw [← and_assoc,← and_assoc,← and_assoc,← and_assoc];simpa only [← and_assoc] using (and_congr (h i) (Iff.rfl (a:=m ≤ i))))
  exact Nat.le_antisymm (le_of_not_gt (fun r => ((v₀ _).mp r).false))
    (le_of_not_gt (fun r => ((v₀ _).mpr r).false))

/-! Use three maxima in each component, and a fourth maximum as a witness for an unissued coordinate. -/
section
open Skew.Hubs.Strand
variable {hub seen key : Mem ℕ} {win : Mem ℕ × Mem ℕ × Mem ℕ × Mem ℕ}

abbrev Tally := Mem ℕ × Mem ℕ × Mem ℕ × Mem ℕ
def hubOK (hub : Mem ℕ) (i : ℕ) := decide (hub i = i)
def rowOK (hub seen : Mem ℕ) (i : ℕ) := hubOK hub i && !(decide (seen i = 0))
def freeAt (a : Strip F) (i : ℕ) := decide (whenOn a i = 0)

def answers (a : Strip F) (d : Ids) (key hub seen : Mem ℕ) : Tally :=
  (tally key (rowOK hub seen) d,tally key (hubOK hub) d,tally key (fun _ => true) d,
    tally key (freeAt a) d)
def choose (z : Tally) (k : ℕ) := Front.winner z.1 z.2.1 z.2.2.1 k
def flag (z : Tally) (k i : ℕ) :=
  decide (z.2.2.2 k = 0) || !(decide (choose z k = i+1))

theorem choose_eq {z : MapData F} (a : Strip F) (k j : ℕ)
    (h : ∀ i, occurs d i ∧ key i = k ↔
      i < z.1.1.1 ∧ supportedAt z i = true ∧ markAt z i = j) :
    choose (answers a d key z.1.2.1 (seenRow z)) k =
      Front.winner (rowVotes z) (hubVotes z) (allVotes z) j := by
  have r : tally key (rowOK z.1.2.1 (seenRow z)) d k = rowVotes z j := by
    refine tally_eq (n:=z.1.1.1) (p:=markAt z) (w:=fitPin z (seenRow z)) ?_
    intro i
    have b := h i
    simp only [rowOK,hubOK,fitPin,supportedAt,Bool.and_eq_true] at b ⊢
    tauto
  have t : tally key (hubOK z.1.2.1) d k = hubVotes z j := by
    refine tally_eq (n:=z.1.1.1) (p:=markAt z) (w:=atHub z) ?_
    intro i
    simp only [hubOK,atHub,Bool.and_eq_true]
    have b := h i
    tauto
  have l : tally key (fun _ => true) d k = allVotes z j :=
    tally_eq (fun i => by simp only [true_and]; exact h i)
  simp only [choose,answers,Front.winner,r,t,l]

theorem unused (a : Strip F) (d : Ids) (key hub seen : Mem ℕ) (k : ℕ) :
    (answers a d key hub seen).2.2.2 k ≠ 0 ↔
      ∃ i, occurs d i ∧ whenOn a i = 0 ∧ key i = k := by
  simpa [answers,freeAt,Nat.pos_iff_ne_zero] using tally_gt d key (freeAt a) k 0

/-! An indexed list of just the incident coordinates suffices to reproduce the chosen pivot on every relevant nonzero component. -/
section
open Skew Skew.Hubs
variable {U H₀ : Type} [Fintype H₀] [Fintype U] {D : Family F (Fin n) U}
  {R : Hubs D H₀} {E : R.Resolution} {M : Table F H₀ (Fin n)}
  {L : Posted F (Fin n)} {x y : Fin n}
  {z : MapData F} {g : Guide E}

section

structure Aligned (L : Posted F (Fin n)) (a : Strip F) (d : Ids) (key : Mem ℕ) : Prop where
  names : Skew.Hubs.Strand.Partition L (fun i => key i.val)
  entries : ∀ k, occurs d k ↔ ∃ i : Fin n, i.val = k ∧ Endpoint L i
  used : ∀ i : Fin n, 0 < whenOn a i.val ↔ L.used i

variable (j₀ : Aligned L a d key)
include j₀

theorem Aligned.has_free (h : Endpoint L x) :
    (answers a d key hub seen).2.2.2 (key x.val) ≠ 0 ↔
      free L (fun i => key i.val) x := by
  rw [unused]
  constructor
  · rintro ⟨i,l,z,u⟩
    obtain ⟨j,rfl,_⟩ := (j₀.entries _).mp l
    exact ⟨j,u.symm,fun v => ((j₀.used _).mpr v).ne' z⟩
  rintro ⟨i,g,f⟩
  exact ⟨_,(j₀.entries _).mpr ⟨i,rfl,(j₀.names.endpoints g).mp h⟩,
    Nat.eq_zero_of_not_pos (mt (j₀.used i).mp f),g.symm⟩

theorem Aligned.identify (h : Endpoint L x) (u : free L (fun i => key i.val) x)
    (s : Sealed E M L) (v : E.Visible) (sp : Guide.Sparse L)
    (r : Shows z g) (p : InputOK R z.1) :
    choose (answers a d key z.1.2.1 (seenRow z)) (key x.val) =
      (r.rep p (R.ofAxis x)).val+1 := by
  have m := s.board.large _ (h.wide s.toLedger)
  rw [← (r.rep_spec p _ m).1,r.votes_at p]
  apply choose_eq
  intro j
  have c (i : Fin n) : key x.val = key i.val ↔ E.row (R.ofAxis x) i ≠ 0 :=
    j₀.names.classify s v sp h u
  rw [p.length]
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨i,rfl,_⟩ := (j₀.entries _).mp t
    have a := (c i).mp e.symm
    have t := E.atom a
    refine ⟨i.isLt,(r.supported p _).mpr ⟨(E.same t).mp m,by rwa [← E.agree t]⟩,?_⟩
    rw [r.pin,Guide.point,g.group.mpr (E.eqv.symm t)]
  rintro ⟨l,t,q⟩
  let i : Fin n := ⟨j,l⟩
  have u : g.point i = g.pin (R.ofAxis x) := Fin.ext ((r.pin i).symm.trans q)
  have r₀ := ((r.supported p i).mp t).2
  rw [E.agree (g.group.mp u)] at r₀
  have w := (c i).mpr r₀
  exact ⟨(j₀.entries _).mpr ⟨i,rfl,(j₀.names.endpoints w).mp h⟩,w.symm⟩

end

/-! No ballot in this component can suppress a coordinate unless it is the support component. -/
theorem Aligned.flag_eq (j₀ : Aligned L a d key) (h : Endpoint L x)
    (s : Sealed E M L) (v : E.Visible) (sp : Guide.Sparse L)
    (r : Shows z g) (p : InputOK R z.1) :
    flag (answers a d key z.1.2.1 (seenRow z)) (key x.val) x.val =
      oldAt (reselect z) x.val := by
  have m := s.board.large _ (h.wide s.toLedger)
  have q : oldAt (reselect z) x.val = true ↔ x ≠ r.rep p (R.ofAxis x) := by
    rw [oldAt_iff,(r.show_new p).speed,Guide.falls,Guide.active,ite_eq_left m,
        Guide.point]
    simp only [Shows.picked,m,↓reduceIte]
  apply Bool.eq_iff_iff.mpr
  rw [q,flag,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  by_cases z' : free L (fun i => key i.val) x
  · have u := (j₀.has_free (hub:=z.1.2.1) (seen:=seenRow z) h).mpr z'
    rw [or_iff_right u,j₀.identify h z' s v sp r p]
    simp only [Nat.add_left_inj,Fin.val_inj,ne_eq,eq_comm]
  · have u := mt (j₀.has_free (hub:=z.1.2.1) (seen:=seenRow z) h).mp z'
    refine iff_of_true (.inl (not_ne_iff.mp u)) ?_
    intro e
    apply z'
    refine j₀.names.must_free s h ?_
    have f : E.row (R.ofAxis x) (r.rep p (R.ofAxis x)) ≠ 0 := r.nonzero p m
    exact fun l => f ((congrArg (E.row (R.ofAxis x)) e).symm.trans l)

end

end

end NR53.Reserve.Strand
