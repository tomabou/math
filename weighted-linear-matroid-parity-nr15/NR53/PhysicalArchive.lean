import NR53.BranchedSend
import NR53.HistoryEnd

/-! Original axis addresses in a stored dictionary. Real fees, the signed physical matrix and every saved frame accompany each numerical move. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
section
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}

section

def realPairs (p : ℕ) (S : Selection r) : Finset (Ordinary.Name p S) :=
  univ.image Sum.inl

def dummyRow (τ : Reprice.Task (Ordinary.Name p S) n) (i : Fin n) :=
  ∃ j : ↥S, i = τ.snd (.inr j)

structure Filed (τ : Reprice.Task (Ordinary.Name p S) n)
    (C : Matrix (Fin n) (Fin n) F) (s : Fin n → ℤ) (z : Depot F) : Prop where
  length : z.1.1.1.1.1 = n
  trace : History τ C s (start z 0) (realPairs p S)
  addr : ∀ i : ↥S, z.1.2 i.val.val = (τ.fst (.inr i)).val
  head : ∀ i : ↥S, z.1.1.1.2.1 (τ.fst (.inr i)).val = (τ.snd (.inr i)).val
  support : ∀ i : Fin n, z.1.1.1.2.2.2 i.val ≠ 0 ↔ dummyRow τ i

theorem not_temporary {k : Ordinary.Name p S} {i : Fin n} (e : τ.name i = k)
    (b : k ∈ realPairs p S) : ¬dummyRow τ i ∧ ∀ j, τ.fst (.inr j) ≠ i := by
  obtain ⟨q,_,rfl⟩ := mem_image.mp b
  constructor
  · rintro ⟨j,rfl⟩
    simp at e
  · rintro j rfl
    simp at e

namespace Filed
variable (u : Filed τ C s z)
include u

theorem at_start (M : ℕ) : History τ C s (start z M) (realPairs p S) :=
  ⟨u.trace.physical,u.trace.depth,u.trace.paint,u.trace.fee⟩

theorem adjust (l : ∀ i : Fin r, live i.val = true ↔ i ∈ S) :
    Filed τ C s (increase z r live b) := by
  refine ⟨u.length,⟨u.trace.physical,u.trace.depth,u.trace.paint,?_⟩,u.addr,u.head,u.support⟩
  intro k mem
  have e (j : Fin n) (c : τ.name j = k) :
      leafPrice n (start (increase z r live b) 0) j = leafPrice n (start z 0) j := by
    have m : Ordinary.adds z.1.1.1.1.1 r live z.1.2 b j.val = 0 := by
      rw [Ordinary.adds,u.length,tab_in _ _ j.isLt,totalN]
      apply sum_eq_zero
      intro i _
      split
      next q =>
        rw [Bool.and_eq_true,decide_eq_true_eq] at q
        let a := (⟨i,(l i).mp q.1⟩ : ↥S)
        exact ((not_temporary c mem).2 a (Fin.ext ((u.addr a).symm.trans q.2))).elim
      · rfl
    have y : (Ordinary.raised z.1.1 r live z.1.2 b).2 j.val = z.1.1.2 j.val := by
      have t : j.val < z.1.1.1.1.1 := by rw [u.length];exact j.isLt
      simp only [Ordinary.raised,tab_in _ _ t,m,Nat.cast_zero,mul_zero,add_zero]
    exact congrArg (fun p => originalPrice j (currentPin n (start z 0) j) p (z.2 j.val)) y
  rw [e _ (τ.left k),e _ (τ.right k)]
  exact u.trace.fee k mem

end Filed

end

/-! The saved addresses of unconsumed units agree with the physical endpoints of their temporary pairs. Reinitializing the source preserves all real leaf costs. -/
namespace Filed
variable (u : Filed τ C s z)

section

include u

theorem named (a : Chart A w J S L z R P f m g) (i : ↥S) :
    m (g i) = τ.fst (.inr i) ∧ g i = τ.snd (.inr i) := by
  have h : m (g i) = τ.fst (.inr i) := Fin.ext ((a.pins.slot i).symm.trans (u.addr i))
  have t : z.1.1.1.2.1 (m (g i)).val = (R.hub (R.ofAxis (m (g i)))).val :=
    a.stack.root.data.hub _
  have e := a.pins.marked i
  rw [(a.aux.single _ e).mate.1,a.aux.head _ e,h,u.head i] at t
  exact ⟨h,Fin.ext t.symm⟩

theorem marked (a : Chart A w J S L z R P f m g) (i : Fin n) :
    f i ↔ dummyRow τ i := by
  constructor
  · intro c
    obtain ⟨j,rfl⟩ := a.pins.all _ c
    exact ⟨_,(u.named a j).2⟩
  · rintro ⟨j,rfl⟩
    rw [← (u.named a j).2]
    exact a.pins.marked j

theorem reset {x : Cabinet F} (a : Chart A w J S L z R P f m g)
    {V B : Type} [Fintype V] {N : Family F (Fin n) V} {Q : Hubs N B}
    {W : B → FamilyOut F (Fin n)} (j : Portals Q x W f m) (v : History τ C s x (realPairs p S)) :
    Filed τ C s (close x z.1.2) := by
  have c := j.stack.root.data
  have o (i : Fin n) : x.1.1.1.1.2.2.2 i.val ≠ 0 ↔ dummyRow τ i := by
    rw [c.input,← u.marked a]
    exact ⟨fun y => by by_contra l; exact y (j.gates.offGate _ l),j.nonzero⟩
  refine ⟨c.length,⟨v.physical,v.depth,v.paint,?_⟩,u.addr,?_,o⟩
  · intro k mem
    have e (i : Fin n) (h : τ.name i = k) :
        leafPrice n (start (close x z.1.2) 0) i = leafPrice n x i := by
      have b := mt (o i).mp (not_temporary h mem).1
      have t : zeroTips x i.val = x.1.1.1.2 i.val := by
        rw [zeroTips,c.length,tab_in _ _ i.isLt,ite_eq_left (not_not.mp b)]
      exact congrArg (fun p => originalPrice i (currentPin n x i) p (x.2 i.val)) t
    rw [e _ (τ.left k),e _ (τ.right k)]
    exact v.fee _ mem
  · intro i
    change x.1.1.1.1.2.1 (τ.fst (.inr i)).val = _
    have h := a.pins.marked i
    rw [← (u.named a i).1,c.hub,(j.single _ h).mate.1,j.head _ h,(u.named a i).2]

end

/-! A tracked physical forest survives the committed run and its source reset. The original matrix, coordinate permutation, real leaf costs and trace remain valid. -/
section

include u

theorem arrive [Fintype H] (a : Chart A w J S (Ordinary.shift L M) z R P f m g)
    (h : Feasible A w L J S) :
    Filed τ C s (Branched.moved z M) := by
  have x := Front.walk (a.stacked M)
  obtain ⟨_,_,_,_,_,_,_,v,_⟩ := x.portals (a.portals h) a.bij
  exact u.reset a v ((u.at_start M).advance x)

theorem full_run (a : Ready A w J S (Ordinary.shift L M) z)
    (h : Feasible A w L J S) : Filed τ C s (Branched.moved z M) := by
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,c⟩ := a
  have e : N = n := c.length.symm.trans u.length
  subst N
  exact u.arrive c h

end

end Filed

end

/-! The paid algorithm from the raw numerical job preserves records of the original physical input. The program never inspects this record as a witness. -/
section
open Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}
variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)

include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Y" => planTo X M

local notation "Z" => ((X,key) : Job F)
variable (u : Ready A (fun i => a i.val) J S (readTree m t) key)
  (h : Feasible A (fun i => a i.val) (readTree m t) J S)
  (lim : G.Maxima A (fun i => a i.val) (readTree m t) J S f)
include u h lim

variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}

theorem through (q : Filed τ C s key) :
    Filed τ C s (send Z).2.1 := by
  have l : Filed τ C s (prepare Z) := q.adjust v
  exact l.full_run (prepared b v u h lim) (commitment b v u h lim).2

end

/-! Original coordinates are a bijection. The physical dictionary permits labeling even when the two basis charts of the input differ by elementary changes of legs. -/
section
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open Ordinary
variable {N : Family F (Fin n) (Name p S)} {B : Hubs N H}
  {e : LocalAxes J S ≃ Fin r} {place : End p S → Fin n}
  {y : Ordinary.Key F}

theorem onto (a : Physical A e B place f) : Function.Surjective place := by
  intro i
  rcases B.cover i with u|⟨j,rfl⟩
  · obtain ⟨k,v⟩ := B.exists_tip (B.ofAxis i)
    exact ⟨(k,true),(a.hub_slot k).symm.trans ((congrArg B.hub v).trans u.symm)⟩
  · exact ⟨(j,false),(a.tip_slot j).symm⟩

def original (a : Physical A e B place f) (w : Fin p → ℤ)
    (L : Prices r h) : Reprice.Task (Name p S) n where
  place := Equiv.ofBijective place ⟨a.inj,onto a⟩
  toll := Ordinary.charge J S w L
  even := by
    rintro (i|i)
    · change (if i ∈ J then -(2*w i) else 2*w i) % 2 = 0
      split <;> omega
    · change -(2*L.price i.val) % 2 = 0
      omega
  viable Q := ∃ K T, Describes J K S T Q ∧ Completed A K T

theorem original_home (a : Physical A e B place f) :
    Recording.label (original a w L) = Wedge.home B := by
  let τ := original a w L
  have v (j : Name p S) : τ.fst j = B.tip j := (a.tip_slot j).symm
  have t (j : Name p S) : τ.snd j = B.hub (B.tag j) := (a.hub_slot j).symm
  funext i
  change τ.snd (τ.name i) = _
  rcases τ.ends i with eq|eq
  · rw [t,← show B.tip (τ.name i) = i from (v _).symm.trans eq]
    rw [show τ.name (B.tip (τ.name i)) = τ.name i by rw [← v,τ.left]]
    rfl
  · rw [eq]
    have k := (t _).symm.trans eq
    exact k.symm.trans ((show B.hub (B.tag (τ.name i)) =
      Wedge.home B (B.hub (B.tag (τ.name i))) by simp [Wedge.home,B.own]).trans
        (congrArg (Wedge.home B) k))

theorem original_gates (a : Physical A e B place f) (i : Fin n) :
    f i ↔ dummyRow (original a w L) i := by
  obtain ⟨⟨k,b⟩,rfl⟩ := onto a i
  rw [a.mask]
  constructor
  · rintro ⟨rfl,j,rfl⟩
    exact ⟨j,rfl⟩
  · rintro ⟨j,h⟩
    have y : (k,b) = (.inr j,true) := a.inj h
    cases y
    exact ⟨rfl,j,rfl⟩

/-! The actual initial signed dictionary carries its own physical trace with the original pair ordering and signed costs. -/
theorem registered (q : SignedChart A e w L B place f y.1)
    (z : ∀ i : ↥S, y.2 i.val.val = (B.tip (.inr i)).val) :
    Filed (original q.toPhysical w L) N.B (Front.paint n (start (seed y) 0).1.1) (seed y) := by
  let a := q.toPhysical
  let x := start (seed y) 0
  let τ := original a w L
  have v (j : Name p S) : τ.fst j = B.tip j := (a.tip_slot j).symm
  have t (j : Name p S) : τ.snd j = B.hub (B.tag j) := (a.hub_slot j).symm
  have s : ∀ i, TrueDepth (piles n x i) :=
    fun _ => ⟨Iff.rfl,fun _ e => (Nat.not_lt_zero _ e).elim⟩
  have r (i) : leafPrice n x i = y.1.2 i.val :=
    original_base (s i) rfl _ _ _
  refine ⟨q.layout.length,⟨?_,s,rfl,?_⟩,?_,?_,?_⟩
  · have m := printed (z:=x) q.layout
    change ∃ u, View N.B (Recording.label τ) (piles n x) (currentPin n x) (entries n x) u
    rw [m.1,m.2,show Recording.label τ = Wedge.home B from original_home a]
    exact ⟨axis F,View.seed _ _ (fun i => by simp [Wedge.home,B.own])
      (fun _ => rfl) (fun i j e => a.clean _ _ ((home_iff B _ _).mp e))⟩
  · intro k _
    change leafPrice n x (τ.fst k) + leafPrice n x (τ.snd k) = _
    rw [r,r,v,t]
    exact congrFun q.price k
  · intro i
    exact (z i).trans (congrArg Fin.val (v _).symm)
  · intro i
    change y.1.1.2.1 (τ.fst (.inr i)).val = (τ.snd (.inr i)).val
    rw [v,t,q.layout.hub]
    rfl
  · intro i
    change y.1.1.2.2.2 i.val ≠ 0 ↔ _
    rw [q.layout.input,← original_gates]
    exact ⟨fun b => by by_contra l;exact b (q.isolated.offGate _ l),
      fun h => by rw [q.isolated.onGate _ h];exact one_ne_zero⟩

end

end NR53.Branched
