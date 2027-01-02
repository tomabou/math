import NR53.RecordWireCost
import NR53.PulseRead
import NR53.ProjectMarks

/-! Generate just three scalar equations for each address emitted by the stopping-time search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.Pulse.Journal
open EchoCheck Wires
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x : Data F} {a : Desk F} {i j : Fin n} {z : MapData F} {k : H}
open Stages Skew.Hubs.Echo
variable {b : Stage (Fin n)} {w : Mem (Bool × ℤ)} {f : Fin n → F}
variable {y : Drive F} {t a m : ℕ} {u : Mem F}
variable {A : (startHubs R y).Resolution} {v : Guide A} {q : Mem ℕ}
open Alarm
variable {r₀ : Alarm.Record} {π : Alarm.Plan}

abbrev Token := Alarm.Addr

def near (y : Drive F) (w : Motion) (i : ℕ) : Eqn F :=
  ((i,if tied y w i then 0 else 1),(i,0),0)

def mateIndex (y : Drive F) (e : Token) := if Alarm.row e < y.1.1.1.2 then Alarm.row e else col e

def lineEq (y : Drive F) (w : Motion) (e : Token) : Eqn F :=
  if Alarm.row e < y.1.1.1.2 then contactEq y w (Alarm.row e) (col e) else source y w (col e)

def pick (y : Drive F) (w : Motion) (r₀ : Alarm.Record) (l : ℕ) :=
  let c := r₀.1
  if l < c then near y w (col (r₀.2 l)) else
  if l-c < c then near y w (mateIndex y (r₀.2 (l-c))) else
  lineEq y w (r₀.2 (l-c-c))

def input (y : Drive F) (w : Motion) (r₀ : Alarm.Record) : SetUp F :=
  let c := r₀.1+(r₀.1+r₀.1)
  (c,tab ((0,0),(0,0),0) c (pick y w r₀))

def outcome (y : Drive F) (w : Motion) (r₀ : Alarm.Record) :=
  Wires.sparse y.1.1.1.1 (input y w r₀)

def SitesOK (y : Drive F) (r₀ : Alarm.Record) :=
  ∀ l < r₀.1, Alarm.row (r₀.2 l) ≤ y.1.1.1.2 ∧ col (r₀.2 l) < y.1.1.1.1

theorem all_lines (y : Drive F) (w : Motion) (r₀ : Alarm.Record) (p : Eqn F → Prop) :
    (∀ i < (input y w r₀).1, p ((input y w r₀).2 i)) ↔
    (∀ l < r₀.1, p (near y w (col (r₀.2 l)))) ∧
    (∀ l < r₀.1, p (near y w (mateIndex y (r₀.2 l)))) ∧
    (∀ l < r₀.1, p (lineEq y w (r₀.2 l))) := by
  let c := r₀.1
  let a := fun k => near y w (col (r₀.2 k))
  let b := fun k => near y w (mateIndex y (r₀.2 k))
  let g := fun k => lineEq y w (r₀.2 k)
  have h : (∀ i < (input y w r₀).1, p ((input y w r₀).2 i)) ↔
      (∀ i < c+(c+c), p (pick y w r₀ i)) :=
    forall_congr' fun _ => forall_congr' fun h => iff_of_eq (congrArg p
      (tab_in ((0,0),(0,0),0) (pick y w r₀) h))
  exact h.trans ((strip (p:=p) (a:=c) (l:=c+c) (f:=a)
    (g:=fun k => if k < c then b k else g (k-c))).trans
      (and_congr_right fun _ => strip (p:=p) (a:=c) (l:=c) (f:=b) (g:=g)))

theorem line_locations (y : Drive F) (w : Motion) (e : Token) :
    (lineEq y w e).1.1 = col e ∧ (lineEq y w e).2.1.1 = mateIndex y e := by
  unfold lineEq contactEq source mateIndex
  dsimp only
  split_ifs <;> exact ⟨rfl,rfl⟩

theorem limits (a : SitesOK y r₀) (c : y.1.1.1.2 ≤ y.1.1.1.1) :
    Bounded y.1.1.1.1 (input y w r₀) := by
  have l (k) (h : k < r₀.1) : mateIndex y (r₀.2 k) < y.1.1.1.1 := by
    unfold mateIndex
    split
    · exact lt_of_lt_of_le ‹_› c
    exact (a _ h).2
  refine (all_lines ..).mpr ⟨fun k t => ⟨(a _ t).2,(a _ t).2⟩,
    fun k t => ⟨l _ t,l _ t⟩,fun k t => ?_⟩
  unfold Legal
  rw [(line_locations ..).1,(line_locations ..).2]
  exact ⟨(a _ t).2,l _ t⟩

/-! Only a recorded endpoint can get a nonzero correction, and it must have its pivot's side and price. -/
section

structure Covers (y : Drive F) (w : Motion) (r₀ : Alarm.Record) : Prop where
  sites : SitesOK y r₀
  base : ∀ i < y.1.1.1.1, (w i).2 < 1 → y.2.1+y.1.2 i = 0 →
    Look.named r₀ y.1.1.1.2 i
  edge : ∀ j < y.1.1.1.2, ∀ i < y.1.1.1.1, (w j).2+(w i).2 < 0 →
    y.1.2 j+y.1.2 i = 0 → Look.named r₀ j i

theorem addresses (q : Look.named r₀ m t) :
    ∃ l < r₀.1, Alarm.row (r₀.2 l) = m ∧ Alarm.col (r₀.2 l) = t := by
  obtain ⟨b,k,h,l⟩ := q
  exact ⟨k,h,by simp [l]⟩

theorem occurs {l : ℕ} (g : l < (input y w r₀).1)
    (p : t = ((input y w r₀).2 l).1.1 ∨ t = ((input y w r₀).2 l).2.1.1) :
    ∃ k < r₀.1, t = Alarm.col (r₀.2 k) ∨ t = mateIndex y (r₀.2 k) := by
  let f := fun z : Eqn F => ∀ t, t = z.1.1 ∨ t = z.2.1.1 →
    ∃ k < r₀.1, t = Alarm.col (r₀.2 k) ∨ t = mateIndex y (r₀.2 k)
  refine (all_lines y w r₀ f).mpr ?_ _ g t p
  refine ⟨fun k h _ a => ⟨k,h,.inl (a.elim id id)⟩,
    fun k h _ a => ⟨k,h,.inr (a.elim id id)⟩,fun k h t a => ⟨k,h,?_⟩⟩
  rwa [← (line_locations y w (r₀.2 k)).1,← (line_locations y w (r₀.2 k)).2]

theorem near_ok (w : Motion) (y : Drive F) (i : ℕ) :
    Holds u (near y w i) ↔ (u i ≠ 0 → tied y w i = true) := by
  cases h : tied y w i <;> simp [Holds,near,h]

variable (d : OnRoot R y) (s : EchoCheck.Speeds w b) (r : Arrives b (startHubs R y))
include d s r

theorem at_tie (i : Fin n) : tied y w i.val = true ↔ Tie y b i := by
  rw [← tie_iff d s r,mask,tab_in _ _ (i.isLt.trans_eq d.data.length.symm)]
  cases tied y w i.val <;> decide

theorem allowed (h : (outcome y w r₀).1 = true) :
    Allowed y b (coeffs n (outcome y w r₀).2) := by
  intro i e
  have a : Wires.Seen (input y w r₀) (input y w r₀).1 i.val :=
    by_contra fun q => e (sparse_zero _ q)
  obtain ⟨l,g,p⟩ := a
  obtain ⟨j,t,m⟩ := occurs g p
  have r₁ : Fits (input y w r₀) (outcome y w r₀).2 := (met_iff ..).mp h
  obtain ⟨a,c,_⟩ := (all_lines ..).mp r₁
  apply (at_tie d s r i).mp
  have z : Holds (outcome y w r₀).2 (near y w i.val) :=
    m.elim (fun v => v.symm ▸ a _ t) (fun v => v.symm ▸ c _ t)
  exact (near_ok ..).mp z e

end

/-! Every nonzero residual must be witnessed by a recorded contact. Nonlisted price pairs vanish even after the shear. -/
section
variable (d : OnRoot R y) (s : EchoCheck.Speeds w b) (r : Arrives b (startHubs R y))

section

include d s r

theorem accept (o : rising y w) (c : Covers y w r₀) (h : Fits (input y w r₀) u)
    (a : Allowed y b (coeffs n u)) :
    Pass (startHubs R y) b (coeffs n u) := by
  have lines := ((all_lines ..).mp h).2.2
  have k (j : Fin n) (v : j.val < y.1.1.1.2) (i : Fin n)
      (l : rate b j + rate b i < 0) (z : b.pin j ≠ b.pin i) :
      Echo.line b (coeffs n u) j ⬝ᵥ (trimmed D y.1.2).B *ᵥ Echo.line b (coeffs n u) i = 0 := by
    by_cases q : y.1.2 j.val+y.1.2 i.val = 0
    · obtain ⟨k,hk,t,g⟩ := addresses (c.edge _ v _ (i.isLt.trans_eq d.data.length.symm)
        (by rw [s.vel,s.vel];exact l) q)
      have m := lines k hk
      rw [lineEq,t,g,ite_eq_left v] at m
      exact (pair_ok d s r o a j i).mp m l z
    rw [Pulse.linear d s r o a,trim_at,trim_at,trim_at,ite_eq_right q]
    by_cases hi : coeffs n u i = 0
    all_goals first | rw [hi,mul_zero,zero_add] | rw [(a i hi).2.2.1,ite_eq_right q,zero_mul,zero_add]
    all_goals
      by_cases hj : coeffs n u j = 0
      · rw [hj,mul_zero]
      rw [(a j hj).2.2.1,ite_eq_right q,zero_mul]
  refine ⟨r.was,fun i e => ⟨(a i e).1,(a i e).2.1⟩,?_,?_⟩
  · intro i l
    change eqRow D y ⬝ᵥ Echo.line b (coeffs n u) i = 0
    by_cases q : y.2.1+y.1.2 i.val = 0
    · obtain ⟨k,hk,t,g⟩ := addresses (c.base _ (i.isLt.trans_eq d.data.length.symm)
        ((s.vel i).trans_lt (Echo.down.mpr l)) q)
      have m := lines k hk
      rw [lineEq,t,g,ite_eq_right (lt_irrefl _)] at m
      exact (source_ok d s r i).mp m l
    rw [Echo.vanishes]
    unfold eqRow
    rw [ite_eq_right q]
    by_cases hi : coeffs n u i = 0
    · rw [hi,zero_mul,sub_zero]
    rw [(a i hi).2.2.1,ite_eq_right q,mul_zero,sub_zero]
  intro i j a₁ c₁ z
  have l := Echo.minus.mpr (.inl ⟨a₁,c₁⟩)
  by_cases t : i.val < y.1.1.1.2
  · exact k i t j l z
  by_cases ju : j.val < y.1.1.1.2
  · change Echo.line b (coeffs n u) i ⬝ᵥ (trimmed D y.1.2).B *ᵥ Echo.line b (coeffs n u) j = 0
    rw [(trimmed D y.1.2).form.skew,k _ ju _ (by omega) z.symm,neg_zero]
  exact upper d a (le_of_not_gt t) (le_of_not_gt ju)

end

/-! For a visible preferred guide, the event test detects the unchanged stage in both directions and returns its exact coefficients. -/
section

include d s r

variable (o : rising y w) (c : Covers y w r₀)
include o c

theorem enough (e : v.stage = b) : (outcome y w r₀).1 = true := by
  let u := fun i => if h : i < n then v.coeff ⟨i,h⟩ else 0
  have a : coeffs n u = v.coeff := by funext i;simp [coeffs,u]
  have t : Allowed y b (coeffs n u) := a.symm ▸ lawful d s r e
  have p : Pass (startHubs R y) b (coeffs n u) := a.symm ▸ passes v r e
  have nearby (k) (h : k < y.1.1.1.1) : Holds u (near y w k) := by
    let i : Fin n := ⟨k,h.trans_eq d.data.length⟩
    exact (near_ok ..).mpr fun v => (at_tie d s r i).mpr (t i v)
  have g := d.data.bound.trans_eq d.data.length.symm
  refine (sparse_ok (limits c.sites g)).mpr ⟨u,(all_lines ..).mpr
    ⟨fun l h => nearby _ (c.sites _ h).2,fun l h => nearby _ ?_,fun l h => ?_⟩⟩
  · unfold mateIndex
    split
    · exact lt_of_lt_of_le ‹_› g
    exact (c.sites _ h).2
  let i : Fin n := ⟨_,(c.sites _ h).2.trans_eq d.data.length⟩
  unfold lineEq
  split
  next hj =>
    let j : Fin n := ⟨_,hj.trans_le d.data.bound⟩
    exact (pair_ok d s r o t j i).mpr fun m z => p.step m z
  exact (source_ok d s r i).mpr (p.head i)

theorem sound (h : (outcome y w r₀).1 = true) :
    Pass (startHubs R y) b (coeffs n (outcome y w r₀).2) :=
  accept d s r o c ((met_iff ..).mp h) (allowed d s r h)

variable [Fintype H]

end

end

/-! The coefficient memory alone gives a pointwise description of the next map. The description is a specification, with no full-array copy. -/
section

def reply (a : Mem F) : Reply F := fun i => (true,a i)

variable (d : OnRoot R y) (s : EchoCheck.Speeds w b) (r : Arrives b (startHubs R y))
include d s r

theorem observe [Fintype H] (o : rising y w) (c : Covers y w r₀)
    (h : (outcome y w r₀).1 = true) :
    Reading y w (reply (outcome y w r₀).2) := by
  obtain ⟨A,v,u,e,a,f⟩ := EchoCheck.named d.lit
  have t := sound d s r o c h
  have k := t.same a r e
  have m := t.unique a r e
  have l : ∀ i, i < y.1.1.1.1 → i < n := fun _ j => j.trans_eq d.data.length
  refine ⟨d.data.bound.trans_eq d.data.length.symm,fun i h => ?_,fun i h => ?_,fun i h => ?_,
    fun i h => ?_⟩
  · let j : Fin n := ⟨i,l _ h⟩
    exact (u.speed j).trans ((show v.velocity j = rate v.stage j from v.speed j).trans
      (by rw [k];exact (s.vel j).symm))
  · let j : Fin n := ⟨i,l _ h⟩
    apply Bool.eq_iff_iff.mpr
    exact (u.full j).trans ((v.hot j).symm.trans (by rw [k];exact (s.hot j).symm))
  · let j : Fin n := ⟨i,l _ h⟩
    exact (u.pin j).trans (by rw [f,k,r.was];exact (d.data.hub j).symm)
  · let j : Fin n := ⟨i,l _ h⟩
    exact (u.value j).trans (congrFun m j)

omit d s r in
theorem omitted {i : ℕ} (a : ¬ ∃ l < r₀.1,
    i = Alarm.col (r₀.2 l) ∨ i = mateIndex y (r₀.2 l)) :
    (outcome y w r₀).2 i = 0 :=
  sparse_zero _ (fun ⟨_,g,p⟩ => a (occurs g p))

end

end NR53.Front.Pulse.Journal
