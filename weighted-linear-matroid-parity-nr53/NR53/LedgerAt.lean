import NR53.IndexHop
import NR53.DrainPacking
import NR53.ThinShift

/-! Maintain exactly the real-pair records. Moving prices at a live singleton cannot touch any of their cells. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}

section
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open Packing
variable {l : IndexStack F}

def ticket (τ : Reprice.Task (Ordinary.Name p S) n) :=
  Drain.identified τ (Ordinary.realId p S)

def Indexed (τ : Reprice.Task (Ordinary.Name p S) n) (z : Depot F) (l : IndexStack F) :=
  IndexStack.Kept (ticket τ) (start z 0) (dummyRow τ) l

theorem Filed.gate_pin (a : Filed τ C s z) (i : ↥S) :
    currentPin n (start z 0) (τ.fst (.inr i)) = τ.snd (.inr i) := by
  have y : (start z 0).1.1.1.1.2.1 (τ.fst (.inr i)).val = (τ.snd (.inr i)).val := a.head i
  rw [currentPin,dite_eq_left (lt_of_eq_of_lt y (τ.snd (.inr i)).isLt)]
  exact Fin.ext y

theorem Indexed.adjust (u : Indexed τ z l) (a : Filed τ C s z)
    (d : ∀ i : Fin r, live i.val = true ↔ i ∈ S) :
    Indexed τ (increase z r live b) l := by
  refine ⟨u.positive,u.thin,u.size,u.count,?_⟩
  intro k e g
  obtain ⟨q,h⟩ := u.slots k e g
  refine ⟨q,h.move IndexStack.flexible paint_odd ?_ (fun _ _ => Pile.Same.refl _)⟩
  intro j t
  have m : Ordinary.adds z.1.1.1.1.1 r live z.1.2 b j.val = 0 := by
    rw [Ordinary.adds,a.length,tab_in _ _ j.isLt,totalN]
    apply sum_eq_zero
    intro i _
    split
    next p =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at p
      let y := (⟨i,(d i).mp p.1⟩ : ↥S)
      have v : τ.fst (.inr y) = j := Fin.ext ((a.addr y).symm.trans p.2)
      exact (g ⟨y,Eq.trans (Eq.symm (show currentPin n (start z 0) j = k from t))
        (by rw [← v,a.gate_pin])⟩).elim
    · rfl
  have v : j.val < z.1.1.1.1.1 := by rw [a.length];exact j.isLt
  change (Ordinary.raised z.1.1 r live z.1.2 b).2 j.val = z.1.1.2 j.val
  simp only [Ordinary.raised,tab_in _ _ v,m,Nat.cast_zero,mul_zero,add_zero]

end

/-! A recovered tag from the actual index stack certifies a tight exchange. Its price, the chosen original IDs and the physical nonsingularity all refer to that same tag. -/
section
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Wedge.Recover Ordinary
variable {Q : H → Tagged F (Fin n) (Fin p)}
  {y : Recovery.Labels.Return F}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Recovery.Extract
namespace Source
variable (q : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)

include q c
local notation "R₀" => startHubs R (Prod.fst (Prod.fst (start z 0)))

variable {d₀ : Packing.IndexStack F}

theorem booked [Fintype H] (b : Feasible A w L J S) (a : Indexed τ z d₀) :
    ∃ Q : H → Tagged F (Fin n) (Fin p),
      Recovery.Groups.Prices R₀ (others R₀ f) (evalAt n z.1.1.2) (Front.paint n (start z 0).1.1) (matrixForm D.form) Q
        (pairFee J w) (Drain.owners R τ rc) ∧
      Faithful A w L J S R₀ (others R₀ f) (fun i => m (g i)) (evalAt n z.1.1.2) (Front.paint n (start z 0).1.1)
        (matrixForm D.form) Q (pairFee J w) ∧
      DirectoryAt R₀ (start z 0).1.1 f Q (d₀.active (start z 0)) := by
  have e : dummyRow τ = f := (funext fun i => propext (q.filed.marked c i)).symm
  have l := a.slots
  rw [e] at l
  obtain ⟨Q,h,u⟩ := l.full c.stack
  have v := q.raw c
  have g₀ : Drain.Data C τ rc (pairFee J w) R (evalAt n z.1.1.2) (Front.paint n (start z 0).1.1)
      (fun i : Fin n => z.2 i.val) (fun i => forget (Q i)) (others R f) :=
    ⟨v.visible,v.clean,h,v.depth,v.odd,v.unique,v.real,v.fee⟩
  have k := g₀.correct u.simple rfl
  refine ⟨Q,⟨k.account.blank,?_,c.stack.root.priced,k.account.price,k.account.dis⟩,
    ⟨?_,?_⟩,Packing.IndexStack.directory (c.rested b) a.positive h u⟩
  · intro j _ _ _ _ _ t;exact ((h.shape paint_odd).real j |>.bound t).1
  · exact q.locate c
  · intro T e y v
    let V := Substitute.Pool.chosen p y.2.2
    obtain ⟨l,x,y',t,u⟩ := v
    have d := k.test (J:=V) (q.flat c T) ⟨x,⟨_,y',t⟩,u⟩
    rw [q.scope c,q.base.test _ _ e] at d
    refine ⟨d,e,?_⟩
    rw [fee_sum,show removed (fun i => m (g i)) T = axes m g T from rfl,unit_fee c] at l
    rw [slack_formula e]
    omega

end Source
end

/-! A paid walk through a previously loaded forest extends its address directory. Rearming only resets a protected source and leaves every reached real part readable. -/
section
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open Packing
variable {l : IndexStack F}

theorem Indexed.rearm {x : Cabinet F} (a : IndexStack.Kept (ticket τ) x f l)
    (t : Portals R x P f m) (u : f = dummyRow τ) :
    Indexed τ (close x b) l := by
  subst f
  refine ⟨a.positive,a.thin,a.size,a.count,?_⟩
  intro k e g
  obtain ⟨q,h⟩ := a.slots k e g
  refine ⟨q,h.move IndexStack.flexible paint_odd ?_ (fun _ _ => Pile.Same.refl _)⟩
  intro j m
  have d := t.stack.root.data
  have z : ¬dummyRow τ j := by
    intro p
    change currentPin n x j = k at m
    rw [(printed d).1,Wedge.home,t.head _ p] at m
    exact g (m ▸ p)
  change zeroTips x j.val = x.1.1.1.2 j.val
  rw [zeroTips,d.length,tab_in _ _ j.isLt,d.input,t.gates.offGate j z,ite_eq_left rfl]

def track (z : Depot F) (M : ℕ) (l : IndexStack F) :=
  (IndexStack.run (start z M,l)).2

theorem Indexed.cross (u : Indexed τ z l) (q : Filed τ C s z)
    (a : Ready A w J S (Ordinary.shift L M) z) (h : Feasible A w L J S) :
    Indexed τ (moved z M) (track z M l) := by
  obtain ⟨N,_,_,_,_,_,_,_,f,m,_,c⟩ := a
  have e : N = n := c.length.symm.trans q.length
  subst N
  have v : f = dummyRow τ := funext fun i => propext (q.marked c i)
  have b : IndexStack.Kept (ticket τ) (start z M) f l := by
    rw [v];exact ⟨u.positive,u.thin,u.size,u.count,u.slots⟩
  have d := b.complete (c.portals h) c.bij
  obtain ⟨_,_,_,_,_,_,_,t,_⟩ := (Front.walk (c.stacked M)).portals (c.portals h) c.bij
  exact Indexed.rearm d t v

end

/-! The exact ordinary instance and certified recovery directory after any valid numerical motion, using only array inputs. -/
section
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Wedge.Recover Ordinary
variable {Q : H → Tagged F (Fin n) (Fin p)}
  {y : Recovery.Labels.Return F}
open Packing
open Recovery.Extract
open Recovery (Region)
variable {d₀ : IndexStack F} {l : Answer} {opt : ℕ × ℕ × Bool}

abbrev Reading (F : Type) := (Depot F × IndexStack F) × (ℕ × ℕ) × Answer × ℕ × ℕ × Bool

def requestAt (z : Depot F) (d : IndexStack F) (r p : ℕ) (l : Answer)
    (c : ℕ × ℕ × Bool) : Reading F := ((z,d),(r,p),l,c)

namespace Reading
variable (x : Reading F)
def rows := x.2.1.1
def pairs := x.2.1.2
def size := x.1.1.1.1.1.1.1
def height := x.1.1.1.1.1.1.2
def cabinet := start x.1.1 0
def book := x.1.2.active x.cabinet

def plan : Command F :=
  orders x.pairs (capacity x.cabinet.1.1) x.cabinet.1.1 (linksAt x.size x.book) x.book.2.2 x.rows x.2.2.1
    x.1.1.1.2 x.2.2.2

def Fits (A : Mat F x.rows x.pairs) (w : Fin x.pairs → ℤ) (L : Prices x.rows h) :=
  Recovery.Extract.Allowed (dispatch x.plan) (13*x.size) ∧
    ∃ z : Region, z.m = 2*x.height+1 ∧ x.size+1 ≤ z.N ∧ z.N ≤ 12*(x.size+1) ∧
      Packing.Sound.{1} x.plan z A w L

end Reading

theorem indexed_read [Fintype H] (q : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)
    (b : Feasible A w L J S) (e : Masks l J S) (a : Light S z) (k : Indexed τ z d₀)
    (hi : S.Nonempty) (lim : 5*z.1.1.1.1.2 ≤ opt.1^12) :
    (requestAt z d₀ r p l opt).Fits A w L := by
  obtain ⟨e₁,e₂⟩ := e.sel
  subst J S
  let y := start z 0
  let x := requestAt z d₀ r p l opt
  have sl : Front.sparse (startHubs R y.1.1) (solver z) :=
    ((neat c.stack.root.data).mp (a.at_start c.length)).slim
  have row (i : ↥(Substitute.Pool.chosen r l.2)) :
      (m (g i)).val < (solver z).1.2 := by rw [← c.pins.slot];exact a.2 i
  obtain ⟨E,inj,_⟩ := c.posted b
  obtain ⟨Q,pr,wt,dir⟩ := q.booked c b k
  have dim : n ≤ 4*(capacity y.1.1+p+1) := by rw [capacity_eq E];exact k.size
  obtain ⟨Z,o,t,u,br⟩ := registered_top dir E sl inj k.count dim
  have l₀ : x.size = n := c.length
  refine ⟨?_,Z,o,by rw [l₀];exact t,by rw [l₀];exact u,?_⟩
  · change Recovery.Extract.Allowed (dispatch x.plan) (13*x.size)
    rw [l₀]
    exact permitted (Y:=y.1.1) (s:=l) E sl inj c.pins.inject
      (Source.singles c) row c.pins.slot hi lim
  · change Packing.Sound.{1} x.plan Z A w L
    change Packing.Sound.{1} (orders p (capacity y.1.1) y.1.1 (linksAt x.size x.book)
      x.book.2.2 r l z.1.2 opt) Z A w L
    rw [l₀]
    exact certify (Y:=y.1.1) (s:=l) E sl inj c.pins.inject
      (Source.singles c) row c.pins.slot pr wt br

end

end NR53.Branched
